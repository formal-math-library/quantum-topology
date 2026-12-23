import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EmbeddedValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Relabel
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.StandardArcs

/-!
# The value of one vertically framed arc

A straight band of one arc with embedded front, framed by the line of sight, does not turn: its
biangle matrix is the weight matrix of its matching. So a band of one arc with injective projection
to the last two coordinates, framed along the first, has the matrix one when it joins the faces, and
that of a minimum when it has both ends on the top with the lower one on the left.

## Main results

* `Canon.QuantumTrace.slabValue_eq_one_of_vertical`
* `Canon.QuantumTrace.slabValue_eq_cupAt_of_vertical`
-/

noncomputable section

open Set Function
open scoped Real

namespace Canon.QuantumTrace

open Tangle

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {e : Fin 1 × Fin 2 ≃ Fin n ⊕ Fin m} {R : Type*} [CommRing R] (ω : Rˣ)
  {g : ℝ → E}

/-- A straight arc with embedded front framed by the line of sight has the weights of its
matching. -/
theorem slabValue_eq_weightMatrix_of_sightVector
    (hg : IsStraightBand e (fun _ => g : Fin 1 ⊕ Fin 0 → ℝ → E) fun _ _ => sightVector)
    (hfront : Injective fun t => (g t 0, g t 2))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, (deriv g t 0, deriv g t 2) ≠ 0)
    (P : PlanarMatching n m) (hP : P.partner (e (0, 0)) = e (0, 1)) :
    slabValue ω e ((fun _ => g, fun _ _ => sightVector) :
      (Fin 1 ⊕ Fin 0 → ℝ → E) × (Fin 1 ⊕ Fin 0 → ℝ → E)) =
        PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) P := by
  have hcurve : hg.tangle.curve = fun _ => g := funext fun c => by cases c <;> rfl
  have hmeet : ∀ p q, hg.tangle.Meets p q → p = q := by
    rintro ⟨a | a, u⟩ ⟨b | b, v⟩ hm
    · refine Prod.ext (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) a b)) (hfront ?_)
      simpa [Tangle.Meets, Tangle.shadow, hcurve] using hm
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0
  have hgen : hg.tangle.IsGeneric := by
    refine ⟨fun c t ht => ?_, fun p q r _ _ _ hm _ => .inl (hmeet p q hm),
      fun p q _ _ hne hm => absurd (hmeet p q hm) hne⟩
    rcases c with i | i
    swap
    · exact i.elim0
    rw [Tangle.deriv_shadow, hcurve]
    exact himm t ht
  have hP' : ∀ i, P.partner (e (i, 0)) = e (i, 1) := fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact hP
  have hF : HasTurns (T := hg.tangle) (fun _ => g) (fun _ _ => sightVector) (∑ _i : Fin 1, 0) := by
    refine Tangle.hasTurns_of_angle (T := hg.tangle) (show IsEmpty (Fin 0) from inferInstance)
      (fun _ _ => π / 2) (fun _ => 0) (fun _ => continuousOn_const) (fun _ => rfl)
      (fun _ => by simp) (fun _ t ht => ?_) (fun _ t _ => ⟨0, by simp⟩)
    rw [frontProjection_apply]
    exact himm t ht
  rw [slabValue_eq_weightMatrix ω hg hgen (fun p q _ _ h => hmeet p q h) P hP' hF]
  simp

/-- A band of one vertically framed arc between the faces has the matrix one. -/
theorem slabValue_eq_one_of_vertical {a l : ℕ} {e : Fin a × Fin 2 ≃ Fin 1 ⊕ Fin 1}
    {γ W : Fin a ⊕ Fin l → ℝ → E} (ha : a = 1) (hl : l = 0) (h : IsSlabBand e γ W)
    (hW : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl i) t = !₂[k, 0, 0])
    (hinj : ∀ i, InjOn (fun t => (γ (.inl i) t 1, γ (.inl i) t 2)) (Icc 0 1)) :
    slabValue ω e (γ, W) = 1 := by
  subst ha hl
  -- the case that the arc starts at the bottom
  have key : ∀ {e : Fin 1 × Fin 2 ≃ Fin 1 ⊕ Fin 1} {γ W : Fin 1 ⊕ Fin 0 → ℝ → E},
      IsSlabBand e γ W → e (0, 0) = .inl 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl 0) t = !₂[k, 0, 0]) →
      InjOn (fun t => (γ (.inl 0) t 1, γ (.inl 0) t 2)) (Icc 0 1) →
      slabValue ω e (γ, W) = 1 := by
    intro e γ W h he hW hinj
    obtain ⟨g, hg, hfront, himm, hhom⟩ := h.exists_straight_across he hW hinj
    have he1 : e (0, 1) = .inr 0 := by
      rcases he1 : e (0, 1) with j | j
      · have := e.injective (he1.trans ((congrArg Sum.inl (Subsingleton.elim j 0)).trans he.symm))
        simp at this
      · rw [Subsingleton.elim j 0]
    rw [slabValue_eq_of_homotopic ω hhom, slabValue_eq_weightMatrix_of_sightVector ω hg hfront himm
      (PlanarMatching.id 1) (by rw [he, he1]; rfl), PlanarMatching.weightMatrix_id]
  rcases he : e (0, 0) with j | j
  · exact key h (he.trans (congrArg _ (Subsingleton.elim j 0))) (hW 0) (hinj 0)
  rw [← slabValue_relabel ω (σ := Equiv.refl _) (τ := Equiv.refl _) (r := fun _ => true)
    (r' := fun i => i.elim0) h]
  refine key h.relabel ?_ (fun t ht => ?_) (fun s hs t ht hst => ?_)
  · rcases he1 : e (0, 1) with k | k
    · simpa [relabelEnd, he1] using Subsingleton.elim k 0
    · have := e.injective (he1.trans ((congrArg Sum.inr (Subsingleton.elim k j)).trans he.symm))
      simp at this
  · exact hW 0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have := hinj 0 (show 1 - s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩) hst
    linarith

/-- A band of one vertically framed arc with both ends on the top, the lower one on the left, has
the matrix of a minimum. -/
theorem slabValue_eq_cupAt_of_vertical {a l : ℕ} {e : Fin a × Fin 2 ≃ Fin 0 ⊕ Fin 2}
    {γ W : Fin a ⊕ Fin l → ℝ → E} (ha : a = 1) (hl : l = 0) (h : IsSlabBand e γ W)
    (hW : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl i) t = !₂[k, 0, 0])
    (hinj : ∀ i, InjOn (fun t => (γ (.inl i) t 1, γ (.inl i) t 2)) (Icc 0 1))
    (horder : γ (.inl (e.symm (.inr 0)).1) (((e.symm (.inr 0)).2 : ℕ) : ℝ) 1 <
      γ (.inl (e.symm (.inr 1)).1) (((e.symm (.inr 1)).2 : ℕ) : ℝ) 1) :
    slabValue ω e (γ, W) = PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω)
      (PlanarMatching.cupAt (0 : Fin 1)) := by
  subst ha hl
  -- the case that the arc starts at the lower end
  have key : ∀ {e : Fin 1 × Fin 2 ≃ Fin 0 ⊕ Fin 2} {γ W : Fin 1 ⊕ Fin 0 → ℝ → E},
      IsSlabBand e γ W → e (0, 0) = .inr 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl 0) t = !₂[k, 0, 0]) →
      InjOn (fun t => (γ (.inl 0) t 1, γ (.inl 0) t 2)) (Icc 0 1) →
      γ (.inl 0) 0 1 < γ (.inl 0) 1 1 →
      slabValue ω e (γ, W) = PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω)
        (PlanarMatching.cupAt (0 : Fin 1)) := by
    intro e γ W h he hW hinj hlt
    obtain ⟨g, hg, hfront, himm, hhom⟩ := h.exists_straight_below he hW hinj hlt
    have he1 : e (0, 1) = .inr 1 := by
      rcases he1 : e (0, 1) with j | j
      · exact j.elim0
      · have : j ≠ 0 := fun hj => by
          have := e.injective (he1.trans ((congrArg Sum.inr hj).trans he.symm))
          simp at this
        exact congrArg Sum.inr (by omega)
    rw [slabValue_eq_of_homotopic ω hhom, slabValue_eq_weightMatrix_of_sightVector ω hg hfront himm
      _ (by rw [he, he1]; exact PlanarMatching.cupAt_partner_inr (0 : Fin 1) 0)]
  obtain ⟨⟨i, b⟩, hb⟩ : ∃ p, e.symm (.inr 0) = p := ⟨_, rfl⟩
  obtain rfl := Subsingleton.elim i 0
  obtain ⟨⟨i, b'⟩, hb'⟩ : ∃ p, e.symm (.inr 1) = p := ⟨_, rfl⟩
  obtain rfl := Subsingleton.elim i 0
  have hbb : b' = b.rev := by
    have : b' ≠ b := fun hbb => by
      have := e.symm.injective ((hb'.trans (by rw [hbb])).trans hb.symm)
      simp at this
    revert this
    fin_cases b <;> fin_cases b' <;> simp
  rw [hb, hb', hbb] at horder
  fin_cases b
  · exact key h (by simpa using (e.symm_apply_eq.1 hb).symm) (hW 0) (hinj 0)
      (by simpa using horder)
  rw [← slabValue_relabel ω (σ := Equiv.refl _) (τ := Equiv.refl _) (r := fun _ => true)
    (r' := fun i => i.elim0) h]
  refine key h.relabel ?_ (fun t ht => ?_) (fun s hs t ht hst => ?_) ?_
  · simpa [relabelEnd] using (e.symm_apply_eq.1 hb).symm
  · exact hW 0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have := hinj 0 (show 1 - s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩) hst
    linarith
  · simpa [relabelCurve, relabelTime] using horder

end Canon.QuantumTrace
