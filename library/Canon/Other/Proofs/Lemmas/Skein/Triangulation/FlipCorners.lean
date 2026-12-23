import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Other.Proofs.Skein.ChekhovFock.Seed

/-!
# Turning about the vertices after a diagonal exchange

The corners of a triangulation after a diagonal exchange map to those before it so that a step
about a vertex goes to a sequence of steps, which is empty only between the two halves of a corner
split by the new diagonal. Hence if no corner comes back to itself before the exchange, none does
after it.
-/

namespace Canon.TriangleGluing

variable {E F F' : Type*} {G : TriangleGluing E F} {G' : TriangleGluing E F'} {i j k l m : E}

/-- The gluing with its faces renamed and the numbering of the sides of each face shifted. -/
def regauge (G : TriangleGluing E F') (π : F ≃ F') (d : F → Fin 3) : TriangleGluing E F where
  side f n := G.side (π f) (n + d f)
  ncard_incidences e := by
    let ψ : F × Fin 3 ≃ F' × Fin 3 :=
      (Equiv.prodShear (Equiv.refl F) fun f => Equiv.addRight (d f)).trans
        (π.prodCongr (Equiv.refl _))
    have : {p : F × Fin 3 | G.side (π p.1) (p.2 + d p.1) = e} =
        ψ.symm '' {p : F' × Fin 3 | G.side p.1 p.2 = e} := by
      rw [Equiv.image_symm_eq_preimage]
      rfl
    rw [this, Set.ncard_image_of_injective _ ψ.symm.injective]
    exact G.ncard_incidences e

/-- Shifting the numbering of sides does not change how corners follow one another. -/
theorem nextCorner_regauge_iff (π : F ≃ F') (d : F → Fin 3) (c c' : F × Fin 3) :
    (G'.regauge π d).NextCorner c c' ↔
      G'.NextCorner (π c.1, c.2 + d c.1) (π c'.1, c'.2 + d c'.1) := by
  simp only [NextCorner, regauge, add_right_comm c'.2 1, ne_eq, Prod.ext_iff, π.apply_eq_iff_eq]
  obtain ⟨f, n⟩ := c
  obtain ⟨g, p⟩ := c'
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, add_right_comm _ _ _⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, add_right_cancel ((add_right_comm _ _ _).trans h)⟩

/-- Shifting the numbering of sides keeps the absence of cycles of corners. -/
theorem regauge_transGen_iff (π : F ≃ F') (d : F → Fin 3) :
    (∀ c, ¬ Relation.TransGen (G'.regauge π d).NextCorner c c) ↔
      ∀ c, ¬ Relation.TransGen G'.NextCorner c c := by
  let ψ : F × Fin 3 ≃ F' × Fin 3 :=
    (Equiv.prodShear (Equiv.refl F) fun f => Equiv.addRight (d f)).trans
      (π.prodCongr (Equiv.refl _))
  constructor <;> intro h c hc
  · refine h (ψ.symm c) (hc.lift ψ.symm fun a b hab => ?_)
    refine (nextCorner_regauge_iff π d _ _).2 ?_
    change G'.NextCorner (ψ (ψ.symm a)) (ψ (ψ.symm b))
    simpa using hab
  · exact h (ψ c) (hc.lift ψ fun a b hab => (nextCorner_regauge_iff π d a b).1 hab)

section Aligned

variable {H : TriangleGluing E F} {T₁ T₂ : F}

/-- If the sides of the square are numbered from the standard starting points, exchanging its
diagonal creates no cycle of corners. -/
theorem not_transGen_nextCorner_of_aligned (hne : T₁ ≠ T₂) (h₁ : G.side T₁ = ![l, k, i])
    (h₂ : G.side T₂ = ![j, m, i]) (h₁' : H.side T₁ = ![m, l, i]) (h₂' : H.side T₂ = ![k, j, i])
    (hf : ∀ f, f ≠ T₁ → f ≠ T₂ → H.side f = G.side f)
    (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c) (c : F × Fin 3) :
    ¬ Relation.TransGen H.NextCorner c c := by
  classical
  -- `ψ` sends a side to the side with the same edge, `φ` a corner to one at the same vertex
  let ψ : F × Fin 3 → F × Fin 3 := fun s =>
    if s.1 = T₁ then ![(T₂, 1), (T₁, 0), (T₁, 2)] s.2
    else if s.1 = T₂ then ![(T₁, 1), (T₂, 0), (T₂, 2)] s.2 else s
  let φ : F × Fin 3 → F × Fin 3 := fun s =>
    if s.1 = T₁ then ![(T₁, 2), (T₁, 0), (T₂, 0)] s.2
    else if s.1 = T₂ then ![(T₂, 2), (T₂, 0), (T₁, 0)] s.2 else s
  have hψ : Function.Injective ψ := by
    rintro ⟨f, n⟩ ⟨g, p⟩ h
    simp only [ψ] at h
    by_cases a : f = T₁ <;> by_cases b : f = T₂ <;> by_cases a' : g = T₁ <;>
      by_cases b' : g = T₂ <;> fin_cases n <;> fin_cases p <;>
      simp_all [Prod.ext_iff, hne.symm]
  have side_eq : ∀ s : F × Fin 3, H.side s.1 s.2 = G.side (ψ s).1 (ψ s).2 := by
    rintro ⟨f, n⟩
    by_cases a : f = T₁
    · subst a; fin_cases n <;> simp [ψ, h₁, h₂, h₁']
    by_cases b : f = T₂
    · subst b; fin_cases n <;> simp [ψ, h₁, h₂, h₂', a]
    simp [ψ, a, b, hf f a b]
  have eq_diag : ∀ s : F × Fin 3, H.side s.1 s.2 = i → s = (T₁, 2) ∨ s = (T₂, 2) := fun s hs => by
    rcases incidences_eq_or_eq_or_eq (a := (T₁, 2)) (b := (T₂, 2)) (c := s) (G := H)
      (by simp [h₁']) (by simp [h₂']) hs with e | e | e
    exacts [absurd (congrArg Prod.fst e) hne, .inl e.symm, .inr e.symm]
  have last : ∀ s : F × Fin 3, H.side s.1 s.2 ≠ i →
      Relation.ReflTransGen G.NextCorner (φ s) (ψ s) := by
    rintro ⟨f, n⟩ hn
    by_cases a : f = T₁
    · subst a
      fin_cases n
      · exact .single (show G.NextCorner (φ (f, 0)) (ψ (f, 0)) from
          ⟨by simp [φ, ψ, h₁, h₂], by simp [φ, ψ, hne.symm]⟩)
      · simp [φ, ψ]; rfl
      · exact absurd (by simp [h₁']) hn
    by_cases b : f = T₂
    · subst b
      fin_cases n
      · exact .single (show G.NextCorner (φ (f, 0)) (ψ (f, 0)) from
          ⟨by simp [φ, ψ, a, h₁, h₂], by simp [φ, ψ, a, hne]⟩)
      · simp [φ, ψ, a]; rfl
      · exact absurd (by simp [h₂']) hn
    simp [φ, ψ, a, b]; rfl
  have first : ∀ s : F × Fin 3, H.side s.1 (s.2 + 1) ≠ i →
      ψ (s.1, s.2 + 1) = ((φ s).1, (φ s).2 + 1) := by
    rintro ⟨f, n⟩ hn
    by_cases a : f = T₁
    · subst a; fin_cases n <;> simp [φ, ψ, h₁'] at hn ⊢
    by_cases b : f = T₂
    · subst b; fin_cases n <;> simp [φ, ψ, h₂', a] at hn ⊢
    simp [φ, ψ, a, b]
  let Split : F × Fin 3 → F × Fin 3 → Prop := fun a b =>
    φ a = φ b ∧ (a = (T₁, 2) ∨ a = (T₂, 2)) ∧ (b = (T₂, 1) ∨ b = (T₁, 1))
  have step : ∀ a b, H.NextCorner a b →
      Relation.TransGen G.NextCorner (φ a) (φ b) ∨ Split a b := fun a b hab => by
    by_cases ha : H.side a.1 a.2 = i
    · right
      rcases eq_diag a ha with rfl | rfl <;>
        rcases eq_diag (b.1, b.2 + 1) (hab.1.trans ha) with e | e <;>
        obtain ⟨f, n⟩ := b <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, e⟩ := e <;>
        obtain rfl : n = 1 := add_right_cancel (e.trans (rfl : (2 : Fin 3) = 1 + 1))
      · exact absurd rfl hab.2
      · simp [Split, φ, hne.symm]
      · simp [Split, φ, hne.symm]
      · exact absurd rfl hab.2
    · left
      refine Relation.TransGen.tail' (last a ha) ⟨?_, ?_⟩
      · change G.side ((φ b).1, (φ b).2 + 1).1 ((φ b).1, (φ b).2 + 1).2 = _
        rw [← first b fun e => ha (hab.1.symm.trans e), ← side_eq, ← side_eq]
        exact hab.1
      · rw [← first b fun e => ha (hab.1.symm.trans e)]
        exact fun e => hab.2 (hψ e)
  have key : ∀ a b, Relation.TransGen H.NextCorner a b →
      Relation.TransGen G.NextCorner (φ a) (φ b) ∨ Split a b := fun a b hab => by
    induction hab with
    | single h => exact step _ _ h
    | tail _ h ih =>
      rcases ih with ih | ⟨e, hx, hy⟩ <;> rcases step _ _ h with h' | ⟨e', hy', hz⟩
      · exact .inl (ih.trans h')
      · exact .inl (e' ▸ ih)
      · exact .inl (e.symm ▸ h')
      · rcases hy with rfl | rfl <;> simp [hne, hne.symm] at hy'
  intro h
  rcases key c c h with h' | ⟨-, h₂, h₁⟩
  · exact hc _ h'
  · rcases h₁ with rfl | rfl <;> simp [hne, hne.symm] at h₂

end Aligned

/-- An exchange does not create a cycle of corners about a vertex. -/
theorem IsFlip.not_transGen_nextCorner (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c)
    (h : G.IsFlip G' i) (c : F' × Fin 3) : ¬ Relation.TransGen G'.NextCorner c c := by
  classical
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩, ⟨d₁', h₁'⟩, ⟨d₂', h₂'⟩, hf⟩ := h
  choose d hd using hf
  let s : F → Fin 3 := fun f => if f = T₁ then -d₁ else if f = T₂ then -d₂ else 0
  let s' : F → Fin 3 := fun f =>
    if h₀ : f = T₁ then -d₁' else if h₀' : f = T₂ then -d₂' else -d f h₀ h₀'
  refine (regauge_transGen_iff (G' := G') π s').1 (fun c => ?_) c
  refine not_transGen_nextCorner_of_aligned (G := G.regauge (Equiv.refl F) s) (i := i) (j := j)
    (k := k) (l := l) (m := m) hne ?_ ?_ ?_ ?_ (fun f a b => ?_)
    ((regauge_transGen_iff (G' := G) (Equiv.refl F) s).2 hc) c <;> funext n <;>
    simp only [regauge, Equiv.refl_apply]
  · simp [s, h₁]
  · simp [s, h₂, hne.symm]
  · simp [s', h₁']
  · simp [s', h₂', hne.symm]
  · simp [s, s', a, b, hd f a b]

end Canon.TriangleGluing
