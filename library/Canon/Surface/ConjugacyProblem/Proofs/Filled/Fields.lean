/-
Multicurves and boundary classes of a marked surface.
-/
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.NormalSurfaces.Conjugacy.Filled.Balls
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Boundary
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Systole

/-!
# Multicurves of a marked surface

A multicurve of a marked surface of genus `G` has at most `3 G - 3` classes and every finite
family of classes has boundary classes.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.inter_eq_zero_iff`: crossing number zero is missing.
* `MarkedSurface.card_le`: multicurves are small.
* `MarkedSurface.exists_isBoundaryFamily`: every family has boundary classes.
-/

noncomputable section

open Set Function Topology Canon Surface Relation
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy.MarkedSurface

variable {G : ℕ} {M : MarkedSurface G}

/-- Two classes have crossing number zero exactly when curves carrying them can miss each
other. -/
theorem inter_eq_zero_iff {p q : M.Curve} {a b : SimpleClosedCurve (𝓡 2) M.carrier}
    (ha : M.Carries a p.1) (hb : M.Carries b q.1) : M.inter p q = 0 ↔ CanMiss a b := by
  obtain ⟨o⟩ := M.nonempty_orientation
  constructor
  · intro h
    obtain ⟨γ, δ, hγ, hδ, ht, hmin, -⟩ := M.exists_minimal_pair p q
    rw [inter_eq_ncard hγ hδ ht hmin, ncard_eq_zero (finite_inter_range o ht)] at h
    exact ⟨γ, δ, hγ.isHomotopicTo ha, hδ.isHomotopicTo hb, disjoint_iff_inter_eq_empty.2 h⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    have he : x.range ∩ y.range = ∅ := hxy.inter_eq
    refine Nat.le_zero.1 ((inter_le_ncard (ha.of_isHomotopicTo hx) (hb.of_isHomotopicTo hy)
      (he ▸ finite_empty)).trans ?_)
    simp [he]

variable (M) in
/-- The Euler characteristic of a marked surface. -/
theorem hasEulerChar : HasEulerChar M.carrier (2 - 2 * (G : ℤ)) := by
  simpa using M.isOfType.hasEulerChar

variable (F₀ : Finset M.Curve)

/-- **A multicurve has at most `3 G - 3` classes.** -/
theorem card_le {C : Finset M.Curve} (hC : (M.curveData F₀).IsMulti C) :
    C.card ≤ 3 * G - 3 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  choose r hr using fun q : M.Curve => q.2
  set q : Fin C.card → M.Curve := fun i => (C.equivFin.symm i).1
  have h := card_le_of_disjointable o M.hasEulerChar (fun i => r (q i))
    (fun i => (hr _).not_null) (fun i j hij hh => hij (C.equivFin.symm.injective
      (Subtype.ext (Subtype.ext ((hr (q i)).unique ((hr (q j)).of_isHomotopicTo hh))))))
    fun i j _ => (inter_eq_zero_iff (hr _) (hr _)).1
      (hC _ (C.equivFin.symm i).2 _ (C.equivFin.symm j).2)
  have := M.two_le
  omega

/-- **Every finite family of classes has boundary classes.** -/
theorem exists_isBoundaryFamily (K : Finset M.Curve) :
    ∃ E, (M.curveData F₀).IsBoundaryFamily K E := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨c, hc, hcar⟩ := M.exists_minimalFamily_carries (fun k : K => k.1)
  obtain ⟨n, e, hen, hemiss, hecount, hesep⟩ :=
    exists_boundary_curves o M.hasEulerChar hc
  choose qe hqe using fun j => M.exists_carries (e j) (hen j)
  let cls : Fin n → M.Curve := fun j => ⟨qe j, e j, hqe j⟩
  refine ⟨Finset.univ.image cls, fun x hx k hk => ?_, fun x hx d => ?_, fun x hx hxK p hp hl => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    show M.inter k (cls j) = 0
    rw [M.inter_comm]
    exact (inter_eq_zero_iff (p := cls j) (hqe j) (hcar ⟨k, hk⟩)).2 (hemiss j ⟨k, hk⟩)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨d₀, hd₀⟩ := d.2
    obtain ⟨d', hgen, hhom, hmin⟩ := exists_homotopic_isMinimalWith o hc hd₀.not_null
    obtain ⟨y, hy, hfin, hcard⟩ := hecount j d' hgen
    show M.inter (cls j) d ≤ 2 * ∑ k ∈ K, M.inter k d
    refine (inter_le_ncard ((hqe j).of_isHomotopicTo hy) (hd₀.of_isHomotopicTo hhom) hfin).trans
      (hcard.trans_eq ?_)
    rw [← Finset.sum_coe_sort K fun k => M.inter k d]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [inter_eq_ncard (hcar k) (hd₀.of_isHomotopicTo hhom) (hgen.transverse k).symm (hmin k).2,
      Set.inter_comm d'.range]
  -- a chain from `x` to `p`, as a sequence
  have key : ∀ {z}, (M.curveData F₀).Linked (Finset.univ.image cls) x z →
      ∃ (w : ℕ → M.Curve) (m : ℕ), w 0 = x ∧ w m = z ∧ ∀ k < m,
      (M.curveData F₀).Off (Finset.univ.image cls) (w k) ∧
        (M.curveData F₀).Off (Finset.univ.image cls) (w (k + 1)) ∧
          M.inter (w k) (w (k + 1)) ≠ 0 := fun {z} h => by
    induction h with
    | refl => exact ⟨fun _ => x, 0, rfl, rfl, fun k hk => absurd hk k.not_lt_zero⟩
    | @tail y z _ hyz ih =>
      obtain ⟨w, m, h0, hm, hs⟩ := ih
      refine ⟨fun k => if k ≤ m then w k else z, m + 1, by simpa using h0, by simp, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · simpa [h.le, Nat.succ_le_of_lt h] using hs k h
      · simp only [le_refl, if_true, hm, Nat.not_succ_le_self, if_false]
        exact hyz
  obtain ⟨w, m, hw0, hwm, hstep⟩ := key hl
  choose r hr using fun q : M.Curve => q.2
  have hm : m ≠ 0 := fun h => hxK (by rw [← hw0, ← h, hwm]; exact hp)
  refine hesep (fun k => r (w k)) m ⟨p, hp⟩ hm (fun k => (hr _).not_null)
    (fun l => (inter_eq_zero_iff (hr _) (hcar l)).1 (by rw [hw0, M.inter_comm]; exact hx l.1 l.2))
    ((hr (w m)).isHomotopicTo (by rw [hwm]; exact hcar ⟨p, hp⟩)) (fun k hk j => ?_)
    fun k hk h => (hstep k hk).2.2 ((inter_eq_zero_iff (hr _) (hr _)).2 h)
  obtain ⟨i, hi⟩ : ∃ i, (M.curveData F₀).Off (Finset.univ.image cls) (w i) ∧ w i = w k := by
    rcases hk.lt_or_eq with h | rfl
    · exact ⟨k, (hstep k h).1, rfl⟩
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact ⟨m' + 1, (hstep m' m'.lt_succ_self).2.1, rfl⟩
  refine (inter_eq_zero_iff (q := cls j) (hr _) (hqe j)).1 ?_
  rw [M.inter_comm, ← hi.2]
  exact hi.1.2 _ (Finset.mem_image_of_mem cls (Finset.mem_univ j))

end NormalSurfaces.Conjugacy.MarkedSurface

end
