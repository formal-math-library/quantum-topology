/-
Lines over a minimal family of curves of different classes.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.CommonPower
import Canon.Surface.ConjugacyProblem.Proofs.Twist.EndOrder
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Isotopic
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Stabiliser

/-!
# Lines over a distinct family

Finitely many lines may be replaced, without a change of ends, by lines over a minimal family of
curves of different classes.  Of these, crossing lines are in position and the lines across one of
them are pairwise in general position.

## Main definitions

* `NormalSurfaces.Conjugacy.IsDistinctFamily`: a minimal family of different classes.

## Main results

* `NormalSurfaces.Conjugacy.exists_lines_in_family`: the replacement.
* `NormalSurfaces.Conjugacy.IsDistinctFamily.across`: crossing lines.
* `NormalSurfaces.Conjugacy.IsDistinctFamily.isGeneralPair`: lines across one line.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] {p : E → M.carrier}

/-- Both directions of a line cross alike. -/
theorem Crosses.inv {S : Set E} {g : Canon.deckTransformations p} (h : Crosses S g) :
    Crosses S g⁻¹ :=
  ⟨h.2.1, (inv_inv g).symm ▸ h.1, fun hs => h.2.2 <| by
    rw [inv_inv] at hs
    exact hs.symm⟩

/-- A minimal family of curves which are pairwise not homotopic and none null-homotopic. -/
structure IsDistinctFamily {ι : Type} (e : ι → SimpleClosedCurve (𝓡 2) M.carrier) : Prop where
  /-- The family is minimal. -/
  minimal : SimpleClosedCurve.IsMinimalFamily e
  /-- No curve is null-homotopic. -/
  not_null : ∀ i z, ¬ LoopHomotopic (e i).toFun fun _ => z
  /-- Different curves are not homotopic. -/
  distinct : ∀ i j, i ≠ j → ¬ (e i).IsHomotopicTo (e j)

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
  (hps : Surjective p)

include hp hps in
/-- **Lines over a distinct family** with the same ends as given ones. -/
theorem exists_lines_in_family {n : ℕ} (X : Fin n → Line p)
    (hX : ∀ i z, ¬ LoopHomotopic (X i).curve.toFun fun _ => z) :
    ∃ (ι : Type) (e : ι → SimpleClosedCurve (𝓡 2) M.carrier) (r : Fin n → ι) (X' : Fin n → Line p),
      IsDistinctFamily e ∧ (∀ i j, (X i).curve.IsHomotopicTo (X j).curve → r i = r j) ∧
      ∀ i, (X' i).curve = e (r i) ∧ (X' i).curve.IsHomotopicTo (X i).curve ∧
        ((X' i).elt = (X i).elt ∨ (X' i).elt = (X i).elt⁻¹) ∧
        ∀ g k : Canon.deckTransformations p,
          SameEnds (X' i).range g k ↔ SameEnds (X i).range g k := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨d, hd, hdc⟩ := SimpleClosedCurve.exists_isMinimalFamily o (fun i => (X i).curve) hX
  -- the least index of each class
  set first : Fin n → Fin n := fun i => (Finset.univ.filter
    fun j => (d j).IsHomotopicTo (d i)).min' ⟨i, by simp [SimpleClosedCurve.IsHomotopicTo.refl]⟩
  have hfirst : ∀ i, (d (first i)).IsHomotopicTo (d i) := fun i =>
    (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter
      fun j => (d j).IsHomotopicTo (d i)) _)).2
  have heq : ∀ i j, (d i).IsHomotopicTo (d j) → first i = first j := fun i j h => by
    have : (Finset.univ.filter fun k => (d k).IsHomotopicTo (d i)) =
        Finset.univ.filter fun k => (d k).IsHomotopicTo (d j) :=
      Finset.filter_congr fun k _ => ⟨fun hk => hk.trans h, fun hk => hk.trans h.symm⟩
    simp only [first, this]
  have hnull : ∀ i z, ¬ LoopHomotopic (d i).toFun fun _ => z := fun i =>
    (hdc i).not_null (hX i)
  have key : ∀ i, ∃ Y : Line p, Y.curve = d (first i) ∧
      (Y.elt = (X i).elt ∨ Y.elt = (X i).elt⁻¹) ∧
        ∀ g k : Canon.deckTransformations p, SameEnds Y.range g k ↔ SameEnds (X i).range g k :=
    fun i => (X i).exists_line_of_isHomotopicTo o hp hps (hX i) ((hfirst i).trans (hdc i))
  choose Y hY using key
  refine ⟨range first, fun i => d i.1, fun i => ⟨first i, mem_range_self i⟩, Y,
    ⟨⟨fun i j h => hd.transverse fun e => h (Subtype.ext e),
      fun i j h => hd.minimal fun e => h (Subtype.ext e),
      fun i j k h h' h'' => hd.triple _ _ _ (fun e => h (Subtype.ext e))
        (fun e => h' (Subtype.ext e)) fun e => h'' (Subtype.ext e)⟩,
      fun i => hnull i.1, ?_⟩,
    fun i j h => Subtype.ext (heq i j (((hdc i).trans h).trans (hdc j).symm)),
    fun i => ⟨(hY i).1, by rw [(hY i).1]; exact (hfirst i).trans (hdc i), (hY i).2⟩⟩
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne hh
  exact hne (Subtype.ext (heq i j (((hfirst i).symm.trans hh).trans (hfirst j))))

variable {ι : Type} {e : ι → SimpleClosedCurve (𝓡 2) M.carrier} {i j k : ι} {L X Y : Line p}

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Lines over different curves of the family are in position. -/
theorem IsDistinctFamily.inPosition (he : IsDistinctFamily e) (hL : L.curve = e i)
    (hX : X.curve = e j) (hij : i ≠ j) : InPosition L X := by
  refine ⟨?_, ?_, ?_, fun z => ?_, fun z => ?_⟩ <;> rw [hL] at * <;> rw [hX] at *
  exacts [he.minimal.transverse hij, he.minimal.minimal hij, he.minimal.minimal hij.symm,
    he.not_null i z, he.not_null j z]

include hp hps

/-- A line across another of the family is over another curve, in position, and meets it. -/
theorem IsDistinctFamily.across (he : IsDistinctFamily e) (hL : L.curve = e i)
    (hX : X.curve = e j) {g : Canon.deckTransformations p} (hg : g = X.elt ∨ g = X.elt⁻¹)
    (hc : Crosses L.range g) :
    i ≠ j ∧ InPosition L X ∧ (L.range ∩ X.range).Nonempty := by
  obtain ⟨o⟩ := M.nonempty_orientation
  have hcX : Crosses L.range X.elt := by
    rcases hg with rfl | rfl
    exacts [hc, inv_inv X.elt ▸ hc.inv]
  obtain ⟨σ, hσ⟩ := exists_isSide o hp L
  have hij : i ≠ j := by
    rintro rfl
    by_cases hdis : Disjoint X.range L.range
    · exact L.not_crosses_of_disjoint hp hσ hdis hcX
    obtain ⟨z, hzX, hzL⟩ := not_disjoint_iff.1 hdis
    have hr := Line.range_eq_of_mem hp (hX.trans hL.symm) hzL hzX
    refine L.zpow_notMem_of_sameEnds hp hcX.1 1 one_ne_zero ?_
    rw [← hr, ← X.zpow_smul_range 1]
    exact smul_mem_smul_set (hr ▸ mem_range_self 0)
  exact ⟨hij, he.inPosition hL hX hij,
    ((he.inPosition hL hX hij).crosses_iff o hp hps).1 hcX⟩

/-- Lines across one line of the family are in general position. -/
theorem IsDistinctFamily.isGeneralPair (he : IsDistinctFamily e) (hL : L.curve = e k)
    (hX : X.curve = e i) (hY : Y.curve = e j) (hki : k ≠ i) (hkj : k ≠ j) :
    IsGeneralPair L X Y := by
  by_cases hij : i = j
  · subst hij
    have hcurve : X.curve = Y.curve := hX.trans hY.symm
    refine ⟨.inl hcurve, fun u _ hx hy => (Line.range_eq_of_mem hp hcurve.symm hx hy).symm,
      fun hne m hm => ⟨fun hmem => hne ?_, fun hmem => hne ?_⟩⟩
    · obtain ⟨d, rfl⟩ := Line.exists_smul_eq hp hps (L := X) hcurve.symm
      have h := (d • X).smul_range_eq_of_mem hp (mem_range_self 0) hmem
      rw [Line.smul_range] at h ⊢
      exact (eq_of_zpow_smul_range_eq hp hps (hX ▸ he.not_null i) d hm h).symm
    · obtain ⟨d, rfl⟩ := Line.exists_smul_eq hp hps (L := Y) hcurve
      have h := (d • Y).smul_range_eq_of_mem hp (mem_range_self 0) hmem
      rw [Line.smul_range] at h ⊢
      exact eq_of_zpow_smul_range_eq hp hps (hY ▸ he.not_null i) d hm h
  refine ⟨.inr (he.inPosition hX hY hij), fun u huL huX huY => ?_,
    fun _ m hm => ⟨fun hmem => ?_, fun hmem => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := huX
    obtain ⟨s, hs⟩ := huL
    obtain ⟨r, hr⟩ := huY
    have h₁ : p (X.lift t) ∈ (e k).range := ⟨s, by rw [← hL, ← L.proj, hs]⟩
    have h₂ : p (X.lift t) ∈ (e i).range := ⟨t, by rw [← hX, ← X.proj]⟩
    have h₃ : p (X.lift t) ∈ (e j).range := ⟨r, by rw [← hY, ← Y.proj, hr]⟩
    exact absurd h₃
      (disjoint_left.1 (he.minimal.triple k i j hki hkj.symm (Ne.symm hij)) ⟨h₁, h₂⟩)
  · exact he.distinct i j hij (hX ▸ hY ▸ isHomotopicTo_of_zpow_smul_range_eq hp
      (hX ▸ he.not_null i) (hY ▸ he.not_null j) hm
      (Y.smul_range_eq_of_mem hp (mem_range_self 0) hmem))
  · exact he.distinct j i (fun h => hij h.symm) (hY ▸ hX ▸ isHomotopicTo_of_zpow_smul_range_eq hp
      (hY ▸ he.not_null j) (hX ▸ he.not_null i) hm
      (X.smul_range_eq_of_mem hp (mem_range_self 0) hmem))

end NormalSurfaces.Conjugacy

end
