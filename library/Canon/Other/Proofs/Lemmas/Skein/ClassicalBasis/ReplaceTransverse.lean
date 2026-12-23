import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Replace

/-!
# A diagram with one piece replaced

When a new piece is immersed and injective, runs through the interior away from the marked points
(except where it contains an end of an arc) and meets the other strands transversally, at most one
at each point, then the curves with this piece put in form a transverse multicurve.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {n : ℕ} {isArc : Fin n → Bool} {c : Fin n → ℝ → S.carrier}
  {i : Fin n} {a b : ℝ} {q : ℝ → S.carrier}

/-- The curves with the path `q` put into the curve `i` on `(a, b)`. -/
def replaceCurve (isArc : Fin n → Bool) (c : Fin n → ℝ → S.carrier) (i : Fin n) (a b : ℝ)
    (q : ℝ → S.carrier) : Fin n → ℝ → S.carrier :=
  Function.update c i (replacePiece (isArc i) a b (c i) q)

/-- The hypotheses under which a piece may be put into the curve `i` of a multicurve. -/
structure IsGoodPiece (isArc : Fin n → Bool) (c : Fin n → ℝ → S.carrier) (i : Fin n) (a b : ℝ)
    (q : ℝ → S.carrier) : Prop where
  le_add_one : b ≤ a + 1
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ q (paramDomain (isArc i) ∩ Ioo a b)
  agrees : ∃ δ > 0, ∀ u ∈ paramDomain (isArc i) ∩ Ioo a b,
    u ∈ Ioo a (a + δ) ∪ Ioo (b - δ) b → q u = c i u
  velocity_ne_zero : ∀ u ∈ paramDomain (isArc i) ∩ Ioo a b,
    curveVelocityWithin S (isArc i) q u ≠ 0
  interior : ∀ u ∈ innerDomain (isArc i) ∩ Ioo a b,
    (𝓡∂ 2).IsInteriorPoint (q u) ∧ q u ∉ S.marked
  endPoint : isArc i = true → ∀ β, endParam β ∈ Ioo a b → q (endParam β) ∈ S.marked ∧
    ((𝓡∂ 2).IsBoundaryPoint (q (endParam β)) → endVelocity S q β 0 ≠ 0)
  injOn : InjOn q (paramDomain (isArc i) ∩ Ioo a b)
  crossing : ∀ u ∈ innerDomain (isArc i) ∩ Ioo a b, ∀ j, ∀ t ∈ innerDomain (isArc j),
    (j = i → OffPiece (isArc i) a b t) → q u = c j t →
      LinearIndependent ℝ ![curveVelocityWithin S (isArc i) q u,
        curveVelocityWithin S (isArc j) (c j) t] ∧
      ∀ j', ∀ t' ∈ innerDomain (isArc j'), (j' = i → OffPiece (isArc i) a b t') →
        q u = c j' t' → j' = j ∧ ∃ k : ℤ, t' = t + k
  endDirection : isArc i = true → ∀ β, endParam β ∈ Ioo a b → ∀ j γ, isArc j = true →
    (j = i → endParam γ ∉ Ioo a b) → q (endParam β) = c j (endParam γ) →
      ∀ r : ℝ, 0 < r → endVelocity S q β ≠ r • endVelocity S (c j) γ

/-- Two admissible shifts of one parameter of an inner domain into an interval differ by zero. -/
lemma innerDomain_add {A : Bool} {k : ℤ} (hk : IsShift A k) {t : ℝ} (ht : t ∈ innerDomain A) :
    t + k ∈ innerDomain A := by
  cases A
  · trivial
  · simpa [hk rfl] using ht

theorem IsGoodPiece.isTransverseMulticurve (h : IsGoodPiece isArc c i a b q)
    (hc : IsTransverseMulticurve S isArc c) :
    IsTransverseMulticurve S isArc (replaceCurve isArc c i a b q) := by
  obtain ⟨δ, hδ, heq⟩ := h.agrees
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hc
  have hab := h.le_add_one
  set c' := replaceCurve isArc c i a b q with hc'
  -- a parameter of a curve lies in the piece, or carries the old point and velocity
  have key : ∀ j, ∀ t ∈ paramDomain (isArc j),
      ((j = i → OffPiece (isArc i) a b t) ∧ c' j t = c j t ∧
        curveVelocityWithin S (isArc j) (c' j) t = curveVelocityWithin S (isArc j) (c j) t) ∨
      (j = i ∧ ∃ k : ℤ, IsShift (isArc i) k ∧ t + k ∈ Ioo a b ∧ c' j t = q (t + k) ∧
        curveVelocityWithin S (isArc j) (c' j) t =
          curveVelocityWithin S (isArc i) q (t + k)) := by
    intro j t ht
    by_cases hji : j = i
    · subst hji
      have e : c' j = replacePiece (isArc j) a b (c j) q := Function.update_self ..
      rcases offPiece_or_exists (isArc j) a b t with ho | ⟨k, hk, hm⟩
      · exact .inl ⟨fun _ => ho, by rw [e, replacePiece_of_offPiece ho],
          by rw [e, velocity_replacePiece_of_offPiece hab hδ (h₁ j) heq ho]⟩
      · exact .inr ⟨rfl, k, hk, hm, by rw [e, replacePiece_of_mem hab hk hm],
          by rw [e, velocity_replacePiece_of_mem hab hk ht hm h.contMDiffOn]⟩
    · have e : c' j = c j := Function.update_of_ne hji ..
      exact .inl ⟨fun h => absurd h hji, by rw [e], by rw [e]⟩
  -- the same at an end of an arc, for the direction into the arc
  have keyEnd : ∀ j β, isArc j = true →
      ((j = i → endParam β ∉ Ioo a b) ∧ c' j (endParam β) = c j (endParam β) ∧
        endVelocity S (c' j) β = endVelocity S (c j) β) ∨
      (j = i ∧ endParam β ∈ Ioo a b ∧ c' j (endParam β) = q (endParam β) ∧
        endVelocity S (c' j) β = endVelocity S q β) := by
    intro j β hj
    have ht : endParam β ∈ paramDomain (isArc j) := by rw [hj]; exact endParam_mem_paramDomain β
    rcases key j _ ht with ⟨ho, e1, e2⟩ | ⟨rfl, k, hk, hm, e1, e2⟩
    · refine .inl ⟨fun hji hm => ho hji 0 (fun _ => rfl) (by simpa using hm), e1, ?_⟩
      rw [endVelocity, endVelocity, ← hj, e2]
    · obtain rfl : k = 0 := hk hj
      simp only [Int.cast_zero, add_zero, hj] at hm e1 e2
      exact .inr ⟨rfl, hm, e1, by rw [endVelocity, endVelocity, e2]⟩
  have inner : ∀ j, ∀ t ∈ innerDomain (isArc j), t ∈ paramDomain (isArc j) :=
    fun j t ht => innerDomain_subset _ ht
  refine ⟨fun j hj => ?_, fun j => ?_, fun j t ht => ?_, fun j hj β => ?_, fun j t ht => ?_,
    fun j l s hs t ht hst hne => ?_, fun j l m r hr s hs t ht hrs hst => ?_,
    fun j l hj hl β γ hβγ hne r hr => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [show c' j = _ from Function.update_self ..]
      exact periodic_replacePiece hab hj (h₁ j hj)
    · rw [show c' j = c j from Function.update_of_ne hji ..]
      exact h₁ j hj
  · by_cases hji : j = i
    · subst hji
      rw [show c' j = _ from Function.update_self ..]
      exact contMDiffOn_replacePiece₁ hab hδ (h₁ j) (h₂ j) h.contMDiffOn heq
    · rw [show c' j = c j from Function.update_of_ne hji ..]
      exact h₂ j
  · rcases key j t ht with ⟨-, -, e2⟩ | ⟨rfl, k, hk, hm, -, e2⟩
    · exact e2 ▸ h₃ j t ht
    · exact e2 ▸ h.velocity_ne_zero _ ⟨add_mem_paramDomain hk ht, hm⟩
  · rcases keyEnd j β hj with ⟨-, e1, e2⟩ | ⟨rfl, hm, e1, e2⟩
    · rw [e1, e2]; exact h₄ j hj β
    · rw [e1, e2]; exact h.endPoint hj β hm
  · rcases key j t (inner j t ht) with ⟨-, e1, -⟩ | ⟨rfl, k, hk, hm, e1, -⟩
    · exact e1 ▸ h₅ j t ht
    · exact e1 ▸ h.interior _ ⟨innerDomain_add hk ht, hm⟩
  · rcases key j s (inner j s hs) with ⟨oj, ej, vj⟩ | ⟨rfl, k, hk, hm, ej, vj⟩
    · rcases key l t (inner l t ht) with ⟨-, el, vl⟩ | ⟨rfl, k', hk', hm', el, vl⟩
      · rw [vj, vl]; exact h₆ j l s hs t ht (by rwa [ej, el] at hst) hne
      · rw [vj, vl]
        exact LinearIndependent.pair_symm_iff.1
          (h.crossing _ ⟨innerDomain_add hk' ht, hm'⟩ j s hs oj
            (by rw [ej, el] at hst; exact hst.symm)).1
    · rcases key l t (inner l t ht) with ⟨ol, el, vl⟩ | ⟨rfl, k', hk', hm', el, vl⟩
      · rw [vj, vl]
        exact (h.crossing _ ⟨innerDomain_add hk hs, hm⟩ l t ht ol (by rwa [ej, el] at hst)).1
      · have e := h.injOn ⟨add_mem_paramDomain hk (inner _ s hs), hm⟩
          ⟨add_mem_paramDomain hk' (inner _ t ht), hm'⟩ (by rwa [ej, el] at hst)
        exact absurd ⟨rfl, k - k', by push_cast; linarith⟩ hne
  · have same : ∀ p, ∀ x ∈ innerDomain (isArc p), ∀ l, ∀ y ∈ innerDomain (isArc l), ∀ k k' : ℤ,
        p = i → l = i → IsShift (isArc i) k → IsShift (isArc i) k' → x + k ∈ Ioo a b →
        y + k' ∈ Ioo a b → q (x + k) = q (y + k') → p = l ∧ ∃ z : ℤ, y = x + z := by
      intro p x hx l y hy k k' hp hl hk hk' hm hm' e
      subst hp hl
      have := h.injOn ⟨add_mem_paramDomain hk (inner _ x hx), hm⟩
        ⟨add_mem_paramDomain hk' (inner _ y hy), hm'⟩ e
      exact ⟨rfl, k - k', by push_cast; linarith⟩
    rcases key j r (inner j r hr) with ⟨oj, ej, -⟩ | ⟨hj, k₁, hk₁, hm₁, ej, -⟩ <;>
      rcases key l s (inner l s hs) with ⟨ol, el, -⟩ | ⟨hl, k₂, hk₂, hm₂, el, -⟩ <;>
      rcases key m t (inner m t ht) with ⟨om, em, -⟩ | ⟨hm, k₃, hk₃, hm₃, em, -⟩ <;>
      rw [ej, el] at hrs <;> rw [el, em] at hst
    · exact h₇ j l m r hr s hs t ht hrs hst
    · obtain ⟨-, hu⟩ := h.crossing _ ⟨innerDomain_add hk₃ (hm ▸ ht), hm₃⟩ j r hr oj
        (hrs.trans hst).symm
      obtain ⟨rfl, z, hz⟩ := hu l s hs ol hst.symm
      exact .inl ⟨rfl, z, hz⟩
    · obtain ⟨-, hu⟩ := h.crossing _ ⟨innerDomain_add hk₂ (hl ▸ hs), hm₂⟩ j r hr oj hrs.symm
      obtain ⟨rfl, z, hz⟩ := hu m t ht om hst
      exact .inr (.inr ⟨rfl, z, hz⟩)
    · exact .inr (.inl (same l s hs m t ht k₂ k₃ hl hm hk₂ hk₃ hm₂ hm₃ hst))
    · obtain ⟨-, hu⟩ := h.crossing _ ⟨innerDomain_add hk₁ (hj ▸ hr), hm₁⟩ l s hs ol hrs
      obtain ⟨rfl, z, hz⟩ := hu m t ht om (hrs.trans hst)
      exact .inr (.inl ⟨rfl, z, hz⟩)
    · exact .inr (.inr (same j r hr m t ht k₁ k₃ hj hm hk₁ hk₃ hm₁ hm₃ (hrs.trans hst)))
    · exact .inl (same j r hr l s hs k₁ k₂ hj hl hk₁ hk₂ hm₁ hm₂ hrs)
    · exact .inl (same j r hr l s hs k₁ k₂ hj hl hk₁ hk₂ hm₁ hm₂ hrs)
  · rcases keyEnd j β hj with ⟨oj, ej, vj⟩ | ⟨rfl, hm, ej, vj⟩ <;>
      rcases keyEnd l γ hl with ⟨ol, el, vl⟩ | ⟨hl', hm', el, vl⟩ <;> rw [ej, el] at hβγ <;>
      rw [vj, vl]
    · exact h₈ j l hj hl β γ hβγ hne r hr
    · subst hl'
      intro he
      refine h.endDirection hl γ hm' j β hj oj hβγ.symm r⁻¹ (inv_pos.2 hr) ?_
      rw [he, inv_smul_smul₀ hr.ne']
    · exact h.endDirection hj β hm l γ hl ol hβγ r hr
    · subst hl'
      rcases Decidable.em (β = γ) with rfl | hb
      · exact absurd ⟨rfl, rfl⟩ hne
      · have : (1 : ℝ) < b - a := by
          cases β <;> cases γ <;> simp [endParam] at hm hm' hb ⊢ <;> linarith [hm.1, hm.2,
              hm'.1, hm'.2]
        linarith

end Canon.MarkedSurface

end
