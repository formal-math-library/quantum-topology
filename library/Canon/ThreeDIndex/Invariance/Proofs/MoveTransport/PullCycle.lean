/-
Cycles before a 2–3 move with the fluxes of cycles after it.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Edges
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Restriction

/-!
# Cycles pulled back across a 2–3 move

At each vertex of the bipyramid the fluxes out of it through the outer sides add up to zero, so a
cycle after the move has, outside the bipyramid and on its outer sides, the fluxes of a cycle
before it.

## Main results

* `SpineCalculus.MoveTransport.sideCorr_unique`
* `SpineCalculus.MoveTransport.exists_cycle_sideCorr`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {m : TwoThreeMove T T'}

/-- The corresponding side, and the map of vertices, are unique. -/
theorem sideCorr_unique {x : T.Tet × Fin 4} {x' y' : T'.Tet × Fin 4} {σ τ : Perm (Fin 4)}
    (h₁ : m.SideCorr x x' σ) (h₂ : m.SideCorr x y' τ) : x' = y' ∧ σ = τ := by
  obtain ⟨_, rfl, rfl⟩ | ⟨j, k, hj, hl, rfl, rfl⟩ := h₁.cases
  · obtain ⟨_, rfl, rfl⟩ | ⟨j', k', hj', -, -, -⟩ := h₂.cases
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨j', hj'.symm⟩ ‹x.1 ∉ Set.range m.oldTet›
  · obtain ⟨hx, -, -⟩ | ⟨j', k', hj', hl', rfl, rfl⟩ := h₂.cases
    · exact absurd ⟨j, hj.symm⟩ hx
    · obtain rfl := m.oldTet_injective (hj.symm.trans hj')
      obtain rfl := missedNew_injective (hl.symm.trans hl')
      exact ⟨rfl, rfl⟩

/-- A new side corresponds to one old side only. -/
theorem sideCorr_injective {x y : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {σ τ : Perm (Fin 4)}
    (h₁ : m.SideCorr x x' σ) (h₂ : m.SideCorr y x' τ) : x = y := by
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hj, hl, rfl, rfl⟩ := h₁.cases
  · obtain ⟨hy, e, -⟩ | ⟨j', k', -, -, e, -⟩ := h₂.cases
    · simp only [Prod.mk.injEq] at e
      have e1 := congrArg Subtype.val (m.keep.injective (Subtype.ext e.1))
      exact Prod.ext e1 e.2
    · exact absurd ⟨k', (congrArg Prod.fst e).symm⟩ (m.keep ⟨x.1, hx⟩).2
  · obtain ⟨hy, e, -⟩ | ⟨j', k', hj', hl', e, hτ⟩ := h₂.cases
    · exact absurd ⟨k, congrArg Prod.fst e⟩ (m.keep ⟨y.1, hy⟩).2
    · subst hτ
      simp only [Prod.mk.injEq] at e
      obtain rfl := m.newTet_injective e.1
      have e2 := congrArg (m.newLabel k) e.2
      simp only [m.newLabel_outerMap, hl, hl', Equiv.swap_apply_right] at e2
      obtain rfl : j = j' := by
        have key : Function.Injective missedOld := by decide
        exact key e2
      exact Prod.ext (hj.trans hj'.symm) (m.oldLabel_injective j (hl.trans hl'.symm))

open Classical in
/-- The flux after the move at the named vertices of a new tetrahedron. -/
def namedFlux (m : TwoThreeMove T T') (φ' : T'.Tet → Fin 4 → Fin 4 → ℤ) (k : Fin 3)
    (v w : Fin 5) : ℤ :=
  if v ≠ missedNew k ∧ w ≠ missedNew k then φ' (m.newTet k) (m.newVertex k v) (m.newVertex k w)
  else 0

/-- The named flux at the vertices of a new tetrahedron. -/
theorem namedFlux_label (φ' : T'.Tet → Fin 4 → Fin 4 → ℤ) (k : Fin 3) (a c : Fin 4) :
    namedFlux m φ' k (m.newLabel k a) (m.newLabel k c) = φ' (m.newTet k) a c := by
  rw [namedFlux, if_pos ⟨m.newLabel_ne k a, m.newLabel_ne k c⟩, m.newVertex_newLabel,
    m.newVertex_newLabel]

/-- The outer fluxes at a named vertex add up to zero. -/
theorem sum_namedFlux {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ' : φ' ∈ T'.peripheralCycles)
    (v : Fin 5) :
    ∑ k, (namedFlux m φ' k v (missedOld 0) + namedFlux m φ' k v (missedOld 1)) = 0 := by
  classical
  have hrow : ∀ k, ∑ w, namedFlux m φ' k v w = 0 := fun k => by
    by_cases hv : v = missedNew k
    · exact sum_eq_zero fun w _ => by simp [namedFlux, hv]
    rw [Fin.sum_univ_succAbove _ (missedNew k),
      show namedFlux m φ' k v (missedNew k) = 0 by simp [namedFlux], zero_add,
      ← Equiv.sum_comp (m.newOrder k)]
    have e : ∀ c, namedFlux m φ' k v ((missedNew k).succAbove (m.newOrder k c)) =
        φ' (m.newTet k) (m.newVertex k v) c := fun c => by
      rw [← namedFlux_label (m := m) φ' k, m.newLabel_newVertex hv]
      rfl
    simp only [e]
    exact peripheralCycle_sum hφ' _ _
  have hanti : ∀ k l, k ≠ l →
      namedFlux m φ' k v (missedNew l) + namedFlux m φ' l v (missedNew k) = 0 := fun k l hkl => by
    have hk : missedNew k ≠ missedNew l := missedNew_injective.ne hkl
    by_cases hvk : v = missedNew k
    · subst hvk
      simp [namedFlux, hk, peripheralCycle_self hφ']
    by_cases hvl : v = missedNew l
    · subst hvl
      simp [namedFlux, hk.symm, peripheralCycle_self hφ']
    have hlab := m.newLabel_newVertex (k := k) (v := missedNew l) hk.symm
    obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hlab
    have hne : m.newVertex k v ≠ m.newVertex k (missedNew l) := fun e => hvl (by
      rw [← m.newLabel_newVertex hvk, e, hlab])
    have h := flux_neighbourSide hφ' (m.newTet k) hne
    rw [hn] at h
    set g := T'.gluingPerm (m.newTet k) (m.newVertex k (missedNew l))
    have e₁ : g (m.newVertex k v) = m.newVertex l v := m.newLabel_injective l (by
      rw [hg _ hne, m.newLabel_newVertex hvk, m.newLabel_newVertex hvl])
    have e₂ : g (m.newVertex k (missedNew l)) = m.newVertex l (missedNew k) := by
      refine m.newLabel_injective l ?_
      rw [m.newLabel_newVertex hk]
      by_contra hne'
      set z := m.newLabel l (g (m.newVertex k (missedNew l))) with hz
      have hzk : z ≠ missedNew k := hne'
      have hzl : z ≠ missedNew l := m.newLabel_ne l _
      have hb : m.newVertex k z ≠ m.newVertex k (missedNew l) := fun e => hzl (by
        rw [← m.newLabel_newVertex hzk, e, hlab])
      exact hb (g.injective (m.newLabel_injective l (by
        rw [hg _ hb, m.newLabel_newVertex hzk, hz])))
    simp only [e₁, e₂] at h
    simp only [namedFlux, hvk, hvl, hk, hk.symm, ne_eq, not_false_eq_true, and_self, if_true]
    omega
  have h01 := hanti 0 1 (by decide)
  have h02 := hanti 0 2 (by decide)
  have h12 := hanti 1 2 (by decide)
  have hdiag : ∀ k, namedFlux m φ' k v (missedNew k) = 0 := fun k => by simp [namedFlux]
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  simp only [Fin.sum_univ_five] at r0 r1 r2
  have d0 := hdiag 0
  have d1 := hdiag 1
  have d2 := hdiag 2
  simp only [show missedNew 0 = 1 from rfl, show missedNew 1 = 2 from rfl,
    show missedNew 2 = 3 from rfl] at h01 h02 h12 d0 d1 d2
  rw [Fin.sum_univ_three, show missedOld 0 = 4 from rfl, show missedOld 1 = 0 from rfl]
  omega

open Classical in
/-- The flux on a side outside the bipyramid read from the cycle after the move. -/
def outerFlux (m : TwoThreeMove T T') (φ' : T'.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet)
    (a b : Fin 4) : ℤ :=
  if h : a ≠ b ∧ ∃ p : (T'.Tet × Fin 4) × Perm (Fin 4), m.SideCorr (t, b) p.1 p.2 then
    φ' h.2.choose.1.1 (h.2.choose.2 a) h.2.choose.1.2
  else 0

/-- The outer flux at a corresponding side. -/
theorem outerFlux_sideCorr (φ' : T'.Tet → Fin 4 → Fin 4 → ℤ) {x : T.Tet × Fin 4}
    {x' : T'.Tet × Fin 4} {σ : Perm (Fin 4)} (hc : m.SideCorr x x' σ) {a : Fin 4}
    (ha : a ≠ x.2) : outerFlux m φ' x.1 a x.2 = φ' x'.1 (σ a) x'.2 := by
  have h : a ≠ x.2 ∧ ∃ p : (T'.Tet × Fin 4) × Perm (Fin 4), m.SideCorr (x.1, x.2) p.1 p.2 :=
    ⟨ha, (x', σ), hc⟩
  rw [outerFlux, dif_pos h]
  obtain ⟨e₁, e₂⟩ := sideCorr_unique h.2.choose_spec hc
  rw [e₁, e₂]

/-- The fluxes out of an old triangle through its outer sides. -/
theorem sum_outerFlux_oldTet {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ}
    (j : Fin 2) (a : Fin 4) :
    ∑ b, outerFlux m φ' (m.oldTet j) a b =
      ∑ k, namedFlux m φ' k (m.oldLabel j a) (missedOld j) := by
  classical
  have key : ∀ k, outerFlux m φ' (m.oldTet j) a (m.oldVertex j (missedNew k)) =
      namedFlux m φ' k (m.oldLabel j a) (missedOld j) := fun k => by
    have hl := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
    by_cases ha : a = m.oldVertex j (missedNew k)
    · subst ha
      rw [outerFlux, dif_neg (fun h => h.1 rfl), hl, namedFlux, if_neg (fun h => h.1 rfl)]
    · rw [outerFlux_sideCorr φ' (m.sideCorr_outer hl) ha, ← namedFlux_label (m := m) φ' k,
        m.newLabel_outerMap_of_ne hl ha, m.newLabel_outerMap, hl, Equiv.swap_apply_right]
  simp only [← key]
  symm
  refine sum_bij_ne_zero (fun k _ _ => m.oldVertex j (missedNew k)) (fun _ _ _ => mem_univ _)
    (fun k _ _ l _ _ e => missedNew_injective ?_) (fun b _ hb => ?_) fun _ _ _ => rfl
  · have := congrArg (m.oldLabel j) e
    rwa [m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm,
      m.oldLabel_oldVertex (missedOld_ne_missedNew j l).symm] at this
  · obtain ⟨-, p, hp⟩ : a ≠ b ∧ ∃ p : (T'.Tet × Fin 4) × Perm (Fin 4),
        m.SideCorr (m.oldTet j, b) p.1 p.2 := by_contra fun h => hb (dif_neg h)
    obtain ⟨hx, -, -⟩ | ⟨j', k, hj, hl, -, -⟩ := hp.cases
    · exact absurd ⟨j, rfl⟩ hx
    · obtain rfl := m.oldTet_injective hj
      have e : m.oldVertex j (missedNew k) = b := by rw [← hl, m.oldVertex_oldLabel]
      exact ⟨k, mem_univ _, by rwa [e], e⟩

/-- The outer fluxes out of a triangle outside the bipyramid. -/
theorem outerFlux_keep {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ' : φ' ∈ T'.peripheralCycles)
    {t : T.Tet} (ht : t ∉ Set.range m.oldTet) (a b : Fin 4) :
    outerFlux m φ' t a b = φ' (m.keep ⟨t, ht⟩).1 a b := by
  by_cases hab : a = b
  · subst hab
    rw [outerFlux, dif_neg (fun h => h.1 rfl), peripheralCycle_self hφ']
  · exact outerFlux_sideCorr φ' (m.sideCorr_keep ht b) hab

open Classical in
/-- **A cycle after the move has the outer fluxes of a cycle before it.** -/
theorem exists_cycle_sideCorr (hi : ∀ t a, T.ideal t a) (φ' : T'.peripheralCycles) :
    ∃ φ : T.peripheralCycles, ∀ x x' σ, m.SideCorr x x' σ → ∀ a, a ≠ x.2 →
      φ'.1 x'.1 (σ a) x'.2 = φ.1 x.1 a x.2 := by
  let inner (t : T.Tet) (b : Fin 4) : Prop := ¬∃ x' σ, m.SideCorr (t, b) x' σ
  let F : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a b =>
    outerFlux m φ'.1 t a b + if inner t b ∧ a ≠ b then -∑ c, outerFlux m φ'.1 t a c else 0
  have hout : ∀ x x' σ, m.SideCorr x x' σ → ∀ a, a ≠ x.2 →
      F x.1 a x.2 = φ'.1 x'.1 (σ a) x'.2 := fun x x' σ hc a ha => by
    simp only [F]
    rw [if_neg fun h => h.1 ⟨x', σ, hc⟩, add_zero, outerFlux_sideCorr _ hc ha]
  have hinner : ∀ t b, inner t b → ∃ j, (t, b) = (m.oldTet j, m.oldVertex j (oldPole j)) :=
    fun t b h => (inner_or_exists_sideCorr m (t, b)).resolve_right h
  have hpole : ∀ j, inner (m.oldTet j) (m.oldVertex j (oldPole j)) := fun j ⟨x', σ, hc⟩ => by
    refine hc.not_isPole rfl ?_
    rw [m.oldLabel_oldVertex (oldPole_spec j).2.1]
    exact (oldPole_spec j).1
  have hF : F ∈ T.peripheralCycles := by
    refine mem_peripheralCycles_of_glue hi (fun t a => ?_) (fun t a => ?_) fun t b a hab => ?_
    · simp only [F]
      rw [if_neg fun h => h.2 rfl, outerFlux, dif_neg fun h => h.1 rfl, add_zero]
    · simp only [F, sum_add_distrib]
      by_cases ht : t ∈ Set.range m.oldTet
      · obtain ⟨j, rfl⟩ := ht
        have honly : ∀ b, inner (m.oldTet j) b → b = m.oldVertex j (oldPole j) := fun b h => by
          obtain ⟨j', e⟩ := hinner _ b h
          obtain rfl := m.oldTet_injective (congrArg Prod.fst e)
          exact congrArg Prod.snd e
        by_cases ha : a = m.oldVertex j (oldPole j)
        · rw [sum_eq_zero (fun b _ => if_neg fun h => h.2 (ha.trans (honly b h.1).symm)), add_zero,
            sum_outerFlux_oldTet, ha, m.oldLabel_oldVertex (oldPole_spec j).2.1]
          have h := sum_namedFlux (m := m) φ'.2 (oldPole j)
          have hz : ∀ k, namedFlux m φ'.1 k (oldPole j) (oldPole j) = 0 := fun k => by
            rw [namedFlux]
            split_ifs
            · exact peripheralCycle_self φ'.2 _ _
            · rfl
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rw [show oldPole 0 = missedOld 1 from rfl] at h hz ⊢
            simpa [sum_add_distrib, hz] using h
          · rw [show oldPole 1 = missedOld 0 from rfl] at h hz ⊢
            simpa [sum_add_distrib, hz] using h
        · rw [sum_eq_single (m.oldVertex j (oldPole j))
            (fun b _ hb => if_neg fun h => hb (honly b h.1)) (fun h => absurd (mem_univ _) h),
            if_pos ⟨hpole j, ha⟩, add_neg_cancel]
      · have hno : ∀ b, ¬inner t b := fun b h => h ⟨_, _, m.sideCorr_keep ht b⟩
        rw [sum_eq_zero (s := univ) (f := fun b => ite _ _ _) fun b _ => if_neg fun h => hno b h.1,
          add_zero]
        simp only [outerFlux_keep φ'.2 ht]
        exact peripheralCycle_sum φ'.2 _ _
    · rcases inner_or_exists_sideCorr m (t, b) with ⟨j, hj⟩ | ⟨x', σ, hc⟩
      · simp only [Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        have hj0 := oldPole_spec j
        have hlp := m.oldLabel_oldVertex hj0.2.1
        obtain ⟨hn, hg⟩ := m.neighbourSide_pole (b := m.oldVertex j (oldPole j))
          (by rw [hlp]; exact hj0.1)
        simp only [hn]
        have hF' : ∀ i c, c ≠ m.oldVertex i (oldPole i) →
            F (m.oldTet i) c (m.oldVertex i (oldPole i)) =
              -∑ k, namedFlux m φ'.1 k (m.oldLabel i c) (missedOld i) := fun i c hc => by
          simp only [F]
          rw [if_pos ⟨hpole i, hc⟩, sum_outerFlux_oldTet, outerFlux, dif_neg, zero_add]
          exact fun h => hpole i ⟨_, _, h.2.choose_spec⟩
        have hlab := hg a hab
        have hne' : T.gluingPerm (m.oldTet j) (m.oldVertex j (oldPole j)) a ≠
            (T.neighbourSide (m.oldTet j) (m.oldVertex j (oldPole j))).2 := by
          rw [← T.gluingPerm_apply_self]
          exact (T.gluingPerm _ _).injective.ne hab
        have heq : ¬IsPole (m.oldLabel j a) := by
          have huniq : ∀ (j : Fin 2) v, IsPole v → v ≠ missedOld j → v = oldPole j := by
            unfold IsPole
            decide
          exact fun h => hab (m.oldLabel_injective j ((huniq j _ h (m.oldLabel_ne j a)).trans
            hlp.symm))
        have hb' : (T.neighbourSide (m.oldTet j) (m.oldVertex j (oldPole j))).2 =
            m.oldVertex j.rev (oldPole j.rev) := by
          obtain ⟨i, e⟩ := hinner (m.oldTet j.rev)
            (T.neighbourSide (m.oldTet j) (m.oldVertex j (oldPole j))).2 fun ⟨y', τ, hy⟩ => by
              rw [← hn, Prod.mk.eta] at hy
              obtain ⟨z', υ, hz⟩ := m.exists_sideCorr_neighbourSide hy
              rw [T.neighbourSide_neighbourSide] at hz
              exact hpole j ⟨z', υ, hz⟩
          obtain rfl := m.oldTet_injective (congrArg Prod.fst e)
          exact congrArg Prod.snd e
        rw [hb'] at hne' ⊢
        rw [hF' _ _ hne', hF' j a hab, hlab, neg_neg]
        have h := sum_namedFlux (m := m) φ'.2 (m.oldLabel j a)
        rw [sum_add_distrib] at h
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · simp only [show Fin.rev (0 : Fin 2) = 1 from rfl]
          omega
        · simp only [show Fin.rev (1 : Fin 2) = 0 from rfl]
          omega
      · obtain ⟨y', τ, hy⟩ := m.exists_sideCorr_neighbourSide hc
        obtain ⟨hn, hg⟩ := m.glue_outer (t, b) x' σ hc y' τ hy
        have hgne : T.gluingPerm t b a ≠ (T.neighbourSide t b).2 := by
          rw [← T.gluingPerm_apply_self]
          exact (T.gluingPerm t b).injective.ne hab
        have hσ : σ a ≠ x'.2 := fun e => hab (σ.injective (e.trans hc.apply.symm))
        have h := flux_neighbourSide φ'.2 x'.1 hσ
        rw [hn, hg] at h
        simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at h
        rw [show F t a b = _ from hout _ _ _ hc a hab, hout _ _ _ hy _ hgne, h]
  exact ⟨⟨F, hF⟩, fun x x' σ hc a ha => (hout x x' σ hc a ha).symm⟩

end SpineCalculus.MoveTransport

end
