/-
Boundaries on the two sides of a 2–3 move.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.ThreeDIndex.EssentialRep
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Edges
import Canon.Lemmas.ThreeDIndex.SideFlux
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Restriction

/-!
# Boundaries across a 2–3 move

A cycle before a 2–3 move that agrees on the sides outside the bipyramid with a boundary after it
is a boundary: every corner of an old truncation triangle is one of a new triangle, and the side
inside the bipyramid is fixed by the sum in its triangle.

## Main results

* `SpineCalculus.MoveTransport.mem_peripheralBoundaries_of_sideCorr`.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- A new tetrahedron with the two named vertices puts them on one cusp vertex. -/
theorem vertexAt_newTet {k l : Fin 3} {v w : Fin 5} (hvk : v ≠ missedNew k) (hwk : w ≠ missedNew k)
    (hvl : v ≠ missedNew l) (hwl : w ≠ missedNew l) (hk : m.newVertex k v ≠ m.newVertex k w)
    (hl : m.newVertex l v ≠ m.newVertex l w) :
    T'.vertexAt ⟨(m.newTet k, m.newVertex k v, m.newVertex k w), hk⟩ =
      T'.vertexAt ⟨(m.newTet l, m.newVertex l v, m.newVertex l w), hl⟩ := by
  rcases eq_or_ne k l with rfl | hkl
  · rfl
  have hlab := m.newLabel_newVertex (k := k) (v := missedNew l) (missedNew_injective.ne hkl.symm)
  obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hlab
  have hu : ∀ {u : Fin 5}, u ≠ missedNew k → u ≠ missedNew l →
      m.newVertex k u ≠ m.newVertex k (missedNew l) ∧
        T'.gluingPerm (m.newTet k) (m.newVertex k (missedNew l)) (m.newVertex k u) =
          m.newVertex l u := fun {u} hk hl => by
    have h1 : m.newVertex k u ≠ m.newVertex k (missedNew l) := fun e => hl (by
      rw [← m.newLabel_newVertex hk, e, hlab])
    refine ⟨h1, m.newLabel_injective l ?_⟩
    rw [hg _ h1, m.newLabel_newVertex hk, m.newLabel_newVertex hl]
  rw [vertexAt_gluingPerm (m.newTet k) (m.newVertex k (missedNew l)) _ _ (hu hvk hvl).1
    (hu hwk hwl).1 hk]
  refine congrArg T'.vertexAt (Subtype.ext ?_)
  show (_, _, _) = (_, _, _)
  rw [hn, (hu hvk hvl).2, (hu hwk hwl).2]

variable {m}

open Classical in
/-- Weights of the new vertices give weights of the old ones, equal across corresponding sides. -/
theorem exists_vertexWeight_sideCorr (u' : T'.CuspVertex → ℤ) :
    ∃ u : T.CuspVertex → ℤ, ∀ x x' φ, m.SideCorr x x' φ → ∀ a c, a ≠ c → a ≠ x.2 → c ≠ x.2 →
      T'.vertexWeight u' x'.1 (φ a) (φ c) = T.vertexWeight u x.1 a c := by
  let U' : Fin 5 → Fin 5 → ℤ := fun v w =>
    T'.vertexWeight u' (m.newTet (freeNewTet v w)) (m.newVertex (freeNewTet v w) v)
      (m.newVertex (freeNewTet v w) w)
  have hU' : ∀ k v w, v ≠ missedNew k → w ≠ missedNew k → v ≠ w →
      T'.vertexWeight u' (m.newTet k) (m.newVertex k v) (m.newVertex k w) = U' v w := by
    intro k v w hv hw hvw
    obtain ⟨hv', hw', -⟩ := freeNewTet_spec v w
    have hne : ∀ l, v ≠ missedNew l → w ≠ missedNew l → m.newVertex l v ≠ m.newVertex l w :=
      fun l h1 h2 e => hvw (by rw [← m.newLabel_newVertex h1, e, m.newLabel_newVertex h2])
    simp only [U']
    rw [vertexWeight_of_ne _ _ (hne k hv hw), vertexWeight_of_ne _ _ (hne _ hv' hw'),
      vertexAt_newTet m hv hw hv' hw']
  let U : T.Tet → Fin 4 → Fin 4 → ℤ := Function.extend m.oldTet
    (fun j a c => U' (m.oldLabel j a) (m.oldLabel j c))
    fun t => if h : t ∉ Set.range m.oldTet then T'.vertexWeight u' (m.keep ⟨t, h⟩).1
      else fun _ _ => 0
  have hold : ∀ j a c, U (m.oldTet j) a c = U' (m.oldLabel j a) (m.oldLabel j c) := fun j a c => by
    simp only [U]
    rw [m.oldTet_injective.extend_apply]
  have hside : ∀ x x' φ, m.SideCorr x x' φ → ∀ a c, a ≠ c → a ≠ x.2 → c ≠ x.2 →
      T'.vertexWeight u' x'.1 (φ a) (φ c) = U x.1 a c := by
    intro x x' φ hc a c hac ha hc'
    obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hj, hl, rfl, rfl⟩ := hc.cases
    · simp only [U, Perm.one_apply]
      rw [Function.extend_apply' _ _ _ hx, dif_pos hx]
    · rw [hj, hold, ← hU' k _ _ (fun e => ha (m.oldLabel_injective j (e.trans hl.symm)))
        (fun e => hc' (m.oldLabel_injective j (e.trans hl.symm)))
        ((m.oldLabel_injective j).ne hac), ← m.newLabel_outerMap_of_ne hl ha,
        ← m.newLabel_outerMap_of_ne hl hc', m.newVertex_newLabel, m.newVertex_newLabel]
  obtain ⟨u, hu⟩ := exists_lift_cuspVertex (T := T) (fun x => U x.1.1 x.1.2.1 x.1.2.2)
    (fun t b a c hac hab hcb => by
      rcases inner_or_exists_sideCorr m (t, b) with ⟨j, hj⟩ | ⟨x', φ, hc⟩
      · simp only [Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        obtain ⟨hn, hg⟩ := m.neighbourSide_pole (b := m.oldVertex j (oldPole j))
          (by rw [m.oldLabel_oldVertex (oldPole_spec j).2.1]; exact (oldPole_spec j).1)
        simp only [hn, hold, hg a hab, hg c hcb]
      · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hc
        obtain ⟨hn, hg⟩ := m.glue_outer (t, b) x' φ hc y' ψ hy
        have hb : φ b = x'.2 := hc.apply
        have hφ : ∀ {v : Fin 4}, v ≠ b → φ v ≠ x'.2 :=
          fun hv e => hv (φ.injective (e.trans hb.symm))
        have hgne : ∀ {v : Fin 4}, v ≠ b →
            T.gluingPerm t b v ≠ (T.neighbourSide t b).2 := fun hv e =>
          hv ((T.gluingPerm t b).injective (e.trans (T.gluingPerm_apply_self t b).symm))
        simp only at hn hg
        show U t a c = U (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c)
        rw [← hside _ _ _ hc a c hac hab hcb, ← hside _ _ _ hy _ _
          ((T.gluingPerm t b).injective.ne hac) (hgne hab) (hgne hcb),
          vertexWeight_of_ne _ _ (φ.injective.ne hac),
          vertexWeight_of_ne _ _ (ψ.injective.ne ((T.gluingPerm t b).injective.ne hac)),
          vertexAt_gluingPerm x'.1 x'.2 (φ a) (φ c) (hφ hab) (hφ hcb) (φ.injective.ne hac)]
        refine congrArg u' (congrArg T'.vertexAt (Subtype.ext ?_))
        show (_, _, _) = (_, _, _)
        rw [hn, hg]
        simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply])
  refine ⟨u, fun x x' φ hc a c hac ha hc' => ?_⟩
  rw [hside x x' φ hc a c hac ha hc', vertexWeight_of_ne _ _ hac, hu]

/-- A cycle before the move that agrees on corresponding sides with a boundary after it is a
boundary. -/
theorem mem_peripheralBoundaries_of_sideCorr (hT : T.IsOrientedIdeal)
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ' : φ' ∈ T'.peripheralBoundaries)
    (h : ∀ x x' σ, m.SideCorr x x' σ → ∀ a, a ≠ x.2 → φ' x'.1 (σ a) x'.2 = φ x.1 a x.2) :
    φ ∈ T.peripheralBoundaries := by
  classical
  obtain ⟨u', rfl⟩ := hφ'
  obtain ⟨u, hu⟩ := exists_vertexWeight_sideCorr (m := m) u'
  have hψ : T.sideFlux (T.vertexWeight u) ∈ T.peripheralCycles :=
    peripheralBoundaries_le hT ⟨u, rfl⟩
  have hout : ∀ x x' σ, m.SideCorr x x' σ → ∀ a, a ≠ x.2 →
      φ x.1 a x.2 = T.sideFlux (T.vertexWeight u) x.1 a x.2 := by
    intro x x' σ hc a ha
    obtain ⟨π, -, rfl, hb⟩ := exists_even_ordering a x.2 ha
    rw [← h x x' σ hc _ ha, ← hb, sideFlux_eq_sign _ x.1 π, ← hc.apply, ← hb, ← Perm.mul_apply,
      ← Perm.mul_apply]
    show T'.sideFlux (T'.vertexWeight u') _ _ _ = _
    rw [sideFlux_eq_sign _ x'.1 (σ * π), Perm.sign_mul, hc.sign, one_mul, Perm.mul_apply,
      Perm.mul_apply, Perm.mul_apply, hu x x' σ hc _ _ (π.injective.ne (by decide)) ha
        (hb ▸ π.injective.ne (by decide)), hu x x' σ hc _ _ (π.injective.ne (by decide)) ha
        (hb ▸ π.injective.ne (by decide))]
  refine ⟨u, funext fun t => funext fun a => ?_⟩
  have hzero : ∀ b, a ≠ b → (∀ j, (t, b) ≠ (m.oldTet j, m.oldVertex j (oldPole j))) →
      T.sideFlux (T.vertexWeight u) t a b = φ t a b := by
    intro b hab hno
    rcases inner_or_exists_sideCorr m (t, b) with ⟨j, hj⟩ | ⟨x', σ, hc⟩
    · exact absurd hj (hno j)
    · exact (hout _ _ _ hc a hab).symm
  have hinner : ∀ b b' j j', (t, b) = (m.oldTet j, m.oldVertex j (oldPole j)) →
      (t, b') = (m.oldTet j', m.oldVertex j' (oldPole j')) → b = b' := by
    intro b b' j j' e e'
    obtain rfl := m.oldTet_injective ((congrArg Prod.fst e).symm.trans (congrArg Prod.fst e'))
    exact (congrArg Prod.snd e).trans (congrArg Prod.snd e').symm
  funext b
  by_cases hab : a = b
  · subst hab
    exact (peripheralCycle_self hψ t a).trans (peripheralCycle_self hφ t a).symm
  by_cases hb : ∀ j, (t, b) ≠ (m.oldTet j, m.oldVertex j (oldPole j))
  · exact hzero b hab hb
  push Not at hb
  obtain ⟨j, hj⟩ := hb
  have hs : ∀ F : T.Tet → Fin 4 → Fin 4 → ℤ, F ∈ T.peripheralCycles →
      F t a b = -∑ c ∈ univ.erase b, F t a c := fun F hF => by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (mem_univ b)]
    exact peripheralCycle_sum hF t a
  show T.sideFlux (T.vertexWeight u) t a b = φ t a b
  rw [hs _ hψ, hs _ hφ]
  refine congrArg _ (sum_congr rfl fun c hc => ?_)
  rcases eq_or_ne a c with rfl | hac
  · exact (peripheralCycle_self hψ t a).trans (peripheralCycle_self hφ t a).symm
  · exact hzero c hac fun j' e => (mem_erase.1 hc).1 (hinner c b j' j e hj)

end SpineCalculus.MoveTransport

end
