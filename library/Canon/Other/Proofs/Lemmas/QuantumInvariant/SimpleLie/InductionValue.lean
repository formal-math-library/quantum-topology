import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.SlotPairing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.DiagonalSurgery
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.Induction

/-!
# The induction on the components of a pairing

In each slot a table for the twist form and one for every colour are given, and the pairings of
an expansion with one table in each slot are values of elements of a ring of series. If in every
slot the step of the induction holds for the specialised elements, then the specialised pairing
with twist forms everywhere, times the divisors, is the combination of those with colours
everywhere. Read at a root of `Z'_g` this gives the invariant of the surgery on the closure.

## Main results

* `Canon.prod_mul_map_eq_sum_of_slotStep`: the induction.
* `Canon.BottomTangleDiagram.IsFramedPresentation.isLieWRTInvariant_of_slotStep`: the invariant.
-/

noncomputable section

namespace Canon

open Function Finset

variable {k P R K ι : Type*} [CommRing k] [CommRing R] [CommRing K] {n : ℕ}
  {c : (Fin n → P) → PowerSeries k} (hc : IsAdicNull (PowerSeries.X : PowerSeries k) c)
  (f : Fin n → Option ι → P → PowerSeries k)

/-- The pairing with the tables chosen by `a`. -/
abbrev slotPairing (a : Fin n → Option ι) : PowerSeries k :=
  tensorPairing hc fun j ↦ f j (a j)

/-- If in every slot the divisor times the twist form is the combination of the colours, the
product of the divisors times the specialised twist value is the combination of the colourings. -/
theorem prod_mul_map_eq_sum_of_slotStep (ψ : R →+* PowerSeries k) (hψ : Injective ψ)
    (ev : R →+* K) (s : Fin n → Finset ι) (u : Fin n → K) (coef : Fin n → ι → K)
    (hrange : ∀ a : Fin n → Option ι, (∀ j, a j = none ∨ ∃ l ∈ s j, a j = some l) →
      slotPairing hc f a ∈ ψ.range)
    (hstep : ∀ (i : Fin n) (a : Fin n → Option ι), (∀ j < i, ∃ l ∈ s j, a j = some l) →
      (∀ j, i ≤ j → a j = none) → ∀ (J : R) (G : ι → R), ψ J = slotPairing hc f a →
        (∀ l ∈ s i, ψ (G l) = slotPairing hc f (update a i (some l))) →
          u i * ev J = ∑ l ∈ s i, coef i l * ev (G l))
    {J : R} (hJ : ψ J = slotPairing hc f fun _ ↦ none) {G : (Fin n → ι) → R}
    (hG : ∀ g ∈ Fintype.piFinset s, ψ (G g) = slotPairing hc f (some ∘ g)) :
    (∏ i, u i) * ev J = ∑ g ∈ Fintype.piFinset s, (∏ i, coef i (g i)) * ev (G g) := by
  classical
  choose! el hel using hrange
  have hv : ∀ (a : Fin n → Option ι) (x : R), (∀ j, a j = none ∨ ∃ l ∈ s j, a j = some l) →
      ψ x = slotPairing hc f a → ev x = ev (el a) := fun a x ha hx ↦
    congrArg ev (hψ (hx.trans (hel a ha).symm))
  rw [hv _ J (fun _ ↦ Or.inl rfl) hJ, prod_mul_eq_sum_of_step s u coef (fun a ↦ ev (el a))]
  · refine sum_congr rfl fun g hg ↦ ?_
    rw [hv (some ∘ g) (G g) (fun j ↦ Or.inr ⟨g j, Fintype.mem_piFinset.1 hg j, rfl⟩) (hG g hg)]
  · intro i a hlt hge
    have ha : ∀ j, a j = none ∨ ∃ l ∈ s j, a j = some l := fun j ↦
      (lt_or_ge j i).elim (fun hj ↦ Or.inr (hlt j hj)) fun hj ↦ Or.inl (hge j hj)
    refine hstep i a hlt hge (el a) (fun l ↦ el (update a i (some l))) (hel a ha) fun l hl ↦
      hel _ fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · exact Or.inr ⟨l, hl, update_self ..⟩
    · rw [update_of_ne hj]
      exact ha j

end Canon

namespace Canon.BottomTangleDiagram

open Function Finset

variable {n : ℕ} {T : BottomTangleDiagram n} {ε : Fin n → ℤˣ} {L F : SpatialFramedLink}
  {I : Type*} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}
  {P R : Type*} [CommRing R] {c : (Fin n → P) → PowerSeries ℂ}

/-- The specialisation of the twist value is the invariant at a root of `Z'_g` of the surgery on
the closure with the signs as framings, when the step holds in every slot and the combination of
the coloured values is the value of the closure in the colour `Ω`. -/
theorem IsFramedPresentation.isLieWRTInvariant_of_slotStep
    (h : T.IsFramedPresentation (fun i => (ε i : ℤ)) L) {M : ClosedOrientedManifold 3}
    (hM : M.IsPresentedBy L) (hζ : D.IsWRTRoot ζ) {u : ℤˣ → ℂ}
    (hu : ∀ e : ℤˣ, u e ≠ 0 ∧ D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (e : ℤ))
      (fun _ => ()) (fun _ : Unit => D.kirbyCandidate ζ) (u e))
    (hF : (T.framedClosure fun i => (ε i : ℤ)).linkDiagram.RepresentsFramed F)
    (hc : IsAdicNull (PowerSeries.X : PowerSeries ℂ) c)
    (f : Fin n → Option (I → ℕ) → P → PowerSeries ℂ)
    (ψ : R →+* PowerSeries ℂ) (hψ : Injective ψ) (ev : R →+* ℂ) (θ : ℤˣ → (I → ℕ) → ℂ)
    (hrange : ∀ a : Fin n → Option (I → ℕ),
      (∀ j, a j = none ∨ ∃ l ∈ (D.kirbyCandidate ζ).support, a j = some l) →
        slotPairing hc f a ∈ ψ.range)
    (hstep : ∀ (i : Fin n) (a : Fin n → Option (I → ℕ)),
      (∀ j < i, ∃ l ∈ (D.kirbyCandidate ζ).support, a j = some l) →
      (∀ j, i ≤ j → a j = none) → ∀ (J : R) (G : (I → ℕ) → R), ψ J = slotPairing hc f a →
        (∀ l ∈ (D.kirbyCandidate ζ).support,
          ψ (G l) = slotPairing hc f (update a i (some l))) →
          u (ε i) * ev J =
            ∑ l ∈ (D.kirbyCandidate ζ).support, D.kirbyCandidate ζ l * θ (ε i) l * ev (G l))
    (hvalue : ∀ G : (Fin n → I → ℕ) → R,
      (∀ g ∈ Fintype.piFinset fun _ : Fin n => (D.kirbyCandidate ζ).support,
        ψ (G g) = slotPairing hc f (some ∘ g)) →
      D.IsLinkColourValue ζ F (fun _ => D.kirbyCandidate ζ)
        (∑ g ∈ Fintype.piFinset fun _ : Fin n => (D.kirbyCandidate ζ).support,
          (∏ i, D.kirbyCandidate ζ (g i) * θ (ε i) (g i)) * ev (G g)))
    {J : R} (hJ : ψ J = slotPairing hc f fun _ ↦ none) :
    M.IsLieWRTInvariant D ζ (ev J) := by
  classical
  choose! el hel using hrange
  have hG : ∀ g ∈ Fintype.piFinset fun _ : Fin n => (D.kirbyCandidate ζ).support,
      ψ (el (some ∘ g)) = slotPairing hc f (some ∘ g) := fun g hg =>
    hel _ fun j => Or.inr ⟨g j, Fintype.mem_piFinset.1 hg j, rfl⟩
  refine h.isLieWRTInvariant hM hζ hu hF ?_
  have key := prod_mul_map_eq_sum_of_slotStep hc f ψ hψ ev (fun _ => (D.kirbyCandidate ζ).support)
    (fun i => u (ε i)) (fun i l => D.kirbyCandidate ζ l * θ (ε i) l)
    (fun a ha => ⟨el a, hel a ha⟩) hstep hJ (G := fun g => el (some ∘ g)) hG
  rw [mul_comm, key]
  exact hvalue _ hG

end Canon.BottomTangleDiagram

end
