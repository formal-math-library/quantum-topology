/-
Holonomy and index across a 2–3 move.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Turning
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Invariance
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Essential
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.PullCycle
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Sides

/-!
# Holonomy and index across a 2–3 move

When the developments of the two triangulations agree outside the bipyramid and have trivial deck
transformations inside it, cycles with equal fluxes on corresponding sides have equal holonomy.  An
essential multicurve and the one it induces are such cycles, and they have one index, so at every
cycle there is one after the move with the same holonomy and the same index.

## Main results

* `SpineCalculus.MoveTransport.exists_isPeripheralIndex_twoThree`
* `SpineCalculus.MoveTransport.range_holonomy_twoThree`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {G P A : Type*} [Group G] [MulAction G P] [AddCommGroup A]

/-- The developments `D` and `D'` agree across a 2–3 move: on corresponding sides the lifted
vertices and the deck transformations are equal, and those inside the bipyramid are trivial. -/
structure AgreesTwoThree (m : TwoThreeMove T T') (D : Development T G P)
    (D' : Development T' G P) : Prop where
  vertex : ∀ x x' σ, m.SideCorr x x' σ → ∀ a, a ≠ x.2 →
    D'.vertex x'.1 (σ a) = D.vertex x.1 a
  deck : ∀ x x' σ, m.SideCorr x x' σ → D'.deck x'.1 x'.2 = D.deck x.1 x.2
  deck_old : ∀ a, m.oldLabel 0 a = 0 → D.deck (m.oldTet 0) a = 1
  deck_new : ∀ k l, k ≠ l → ∀ a, m.newLabel k a = missedNew l → D'.deck (m.newTet k) a = 1

variable {m : TwoThreeMove T T'} {D : Development T G P} {D' : Development T' G P}

/-- Cycles with equal fluxes on corresponding sides have equal holonomy. -/
theorem AgreesTwoThree.holonomy_eq (h : AgreesTwoThree m D D') (ξ : Shift G P A)
    [IsAddTorsionFree A] {φ : T.peripheralCycles} {φ' : T'.peripheralCycles}
    (hφ : ∀ x x' σ, m.SideCorr x x' σ → ∀ a, a ≠ x.2 →
      φ'.1 x'.1 (σ a) x'.2 = φ.1 x.1 a x.2) : D'.holonomy ξ φ' = D.holonomy ξ φ := by
  classical
  have hside : ∀ x x' σ, m.SideCorr x x' σ →
      sideShift D' ξ φ'.1 x' = sideShift D ξ φ.1 x := by
    intro x x' σ hc
    symm
    refine sum_equiv σ (fun a => ?_) fun a ha => ?_
    · simp [← hc.apply]
    · have ha := (mem_filter.1 ha).2
      rw [hφ x x' σ hc a ha, crossing_eq D ξ _ ha,
        crossing_eq D' ξ _ fun e => ha (σ.injective (e.trans hc.apply.symm)),
        h.deck x x' σ hc, h.vertex x x' σ hc a ha]
  have hold : ∀ x, sideShift D ξ φ.1 x ≠ 0 → ∃ x' σ, m.SideCorr x x' σ := by
    intro x hx
    refine (inner_or_exists_sideCorr m x).resolve_left fun ⟨j, hj⟩ => hx ?_
    subst hj
    refine sum_eq_zero fun a _ => ?_
    rw [crossing_eq_zero, zsmul_zero]
    have h0 : m.oldLabel 0 (m.oldVertex 0 0) = 0 := m.oldLabel_oldVertex (by decide)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact h.deck_old _ h0
    · have hd := D.deck_neighbour (m.oldTet 0) (m.oldVertex 0 0)
      rw [(m.neighbourSide_inner h0).1, h.deck_old _ h0, inv_one] at hd
      exact hd
  have hnew : ∀ x', sideShift D' ξ φ'.1 x' ≠ 0 → ∃ x σ, m.SideCorr x x' σ := by
    intro x' hx
    refine (m.inner_or_sideCorr x').resolve_left fun ⟨k, l, hkl, hk, hl⟩ => hx ?_
    refine sum_eq_zero fun a _ => ?_
    rw [crossing_eq_zero D' ξ (by rw [hk]; exact h.deck_new k l hkl _ hl), zsmul_zero]
  have e : ∑ x, sideShift D ξ φ.1 x = ∑ x', sideShift D' ξ φ'.1 x' := by
    refine sum_bij_ne_zero (fun x _ hx => (hold x hx).choose) (fun _ _ _ => mem_univ _)
      (fun x _ hx y _ hy hxy => ?_) (fun x' _ hx' => ?_) fun x _ hx => ?_
    · obtain ⟨σ, hσ⟩ := (hold x hx).choose_spec
      obtain ⟨τ, hτ⟩ := (hold y hy).choose_spec
      rw [← hxy] at hτ
      exact sideCorr_injective hσ hτ
    · obtain ⟨x, σ, hc⟩ := hnew x' hx'
      have hx : sideShift D ξ φ.1 x ≠ 0 := hside x x' σ hc ▸ hx'
      obtain ⟨τ, hτ⟩ := (hold x hx).choose_spec
      exact ⟨x, mem_univ _, hx, (sideCorr_unique hτ hc).1⟩
    · obtain ⟨σ, hσ⟩ := (hold x hx).choose_spec
      exact (hside x _ σ hσ).symm
  rw [sum_sideShift, sum_sideShift, ← two_nsmul, ← two_nsmul] at e
  exact (nsmul_right_injective two_ne_zero e).symm

/-- The induced multicurve has the fluxes of the multicurve on corresponding sides. -/
theorem sideFlux_induced (γ : T.NormalMulticurve) (h : ∀ f, Perm.sign (T'.perm f) = -1)
    {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {σ : Perm (Fin 4)} (hc : m.SideCorr x x' σ)
    {a : Fin 4} (ha : a ≠ x.2) :
    T'.sideFlux (m.induced γ h).cornerTurning x'.1 (σ a) x'.2 =
      T.sideFlux γ.cornerTurning x.1 a x.2 := by
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a x.2 ha
  have e := congrArg signedCount (m.sideCrossings_inducedArcs γ hc π hb)
  simp only [sideCrossings, signedCount_append, signedCount_reverse_not] at e
  rw [← hc.apply, ← hb, ← Perm.mul_apply, ← Perm.mul_apply,
    sideFlux_eq _ x'.1 (σ * π) (by rw [Perm.sign_mul, hc.sign, hπ, mul_one]),
    sideFlux_eq _ x.1 π hπ]
  simp only [NormalMulticurve.cornerTurning, TwoThreeMove.induced, Perm.mul_apply] at e ⊢
  linarith

/-- **Holonomy and index are carried across a 2–3 move.** -/
theorem exists_isPeripheralIndex_twoThree (h : AgreesTwoThree m D D') (ξ : Shift G P A)
    [IsAddTorsionFree A] (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped) (hE : T.IsOneEfficient)
    (hE' : T'.IsOneEfficient)
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
    (hinj : ∀ t, Function.Injective (D.vertex t)) (φ : T.peripheralCycles) :
    ∃ φ' : T'.peripheralCycles, D'.holonomy ξ φ' = D.holonomy ξ φ ∧
      ∃ I, T.IsPeripheralIndex φ I ∧ T'.IsPeripheralIndex φ' I := by
  obtain ⟨γ, hγ, hx⟩ := exists_essential_homologyClass hT.1 (φ : T.PeripheralHomology)
  set γ' := m.induced γ hT'.1.2
  have hγ' : γ'.IsEssential := isEssential_induced hT.1 hT'.1 hγ
  obtain ⟨I, hI, hI'⟩ :=
    m.exists_isIndexSum hT hT' hE hE' (m.isInduced_induced γ hT'.1.2)
  refine ⟨⟨_, γ'.sideFlux_mem_peripheralCycles⟩, ?_, I, ⟨⟨γ, hγ, hx⟩, fun δ hδ hδx =>
    hT.isIndexSum_of_homologyClass_eq hγ hδ (hx.trans hδx.symm) hI⟩, ⟨γ', hγ', rfl⟩,
    fun δ hδ hδx => hT'.isIndexSum_of_homologyClass_eq hγ' hδ hδx.symm hI'⟩
  rw [h.holonomy_eq ξ (φ := ⟨_, γ.sideFlux_mem_peripheralCycles⟩)
    fun x x' σ hc a ha => sideFlux_induced γ hT'.1.2 hc ha]
  exact holonomy_eq_of_homologyClass_eq D ξ hT.1 hfree hinj hx

/-- **A 2–3 move keeps the range of the holonomy.** -/
theorem range_holonomy_twoThree (h : AgreesTwoThree m D D') (ξ : Shift G P A)
    [IsAddTorsionFree A] (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
    (hinj : ∀ t, Function.Injective (D.vertex t)) :
    (D'.holonomy ξ).range = (D.holonomy ξ).range := by
  refine le_antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨φ', rfl⟩ := hz
    obtain ⟨φ, hφ⟩ := exists_cycle_sideCorr (m := m) hT.1 φ'
    exact ⟨φ, (h.holonomy_eq ξ hφ).symm⟩
  · obtain ⟨φ, rfl⟩ := hz
    obtain ⟨γ, -, hx⟩ := exists_essential_homologyClass hT (φ : T.PeripheralHomology)
    refine ⟨⟨_, (m.induced γ hT'.2).sideFlux_mem_peripheralCycles⟩, ?_⟩
    rw [h.holonomy_eq ξ (φ := ⟨_, γ.sideFlux_mem_peripheralCycles⟩)
      fun x x' σ hc a ha => sideFlux_induced γ hT'.2 hc ha]
    exact holonomy_eq_of_homologyClass_eq D ξ hT hfree hinj hx

end SpineCalculus.MoveTransport

end
