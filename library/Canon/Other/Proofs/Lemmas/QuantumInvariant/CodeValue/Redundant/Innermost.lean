import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# An innermost redundant curve

Disjoint curves outside a maximal cut system each separate the complement of the system, and one
of them bounds a piece of this complement that holds none of the others.

## Main results

* `CutVertex.exists_innermost`
* `CutVertex.redundant_induction`: adding innermost curves gives every such family.
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [T2Space F] in
/-- The points of a simple closed curve form a connected set. -/
theorem SimpleClosedCurve.isConnected_range (γ : SimpleClosedCurve (𝓡 2) F) :
    IsConnected γ.range :=
  _root_.isConnected_range γ.contMDiff_toFun.continuous

namespace CutVertex

variable {g m : ℕ}

omit [T2Space F] in
/-- Different indices of a cut system are different curves. -/
theorem curve_injective (x : CutVertex g F) : Injective x.curve := fun i i' h => by
  by_contra hne
  obtain ⟨t, ht⟩ := (x.curve i).isConnected_range.nonempty
  exact disjoint_left.1 (x.isCutSystem.1 hne) ht (h ▸ ht)

/-- Among disjoint curves containing a maximal cut system and more, some curve outside the system
bounds a piece of the complement of the system that misses all the curves. -/
theorem exists_innermost (x : CutVertex g F) {a : Fin m → SimpleClosedCurve (𝓡 2) F}
    (ha : Pairwise (Disjoint on fun j => (a j).range)) {e : Fin g → Fin m}
    (hx : ∀ i, a (e i) = x.curve i) {j₀ : Fin m} (hj₀ : j₀ ∉ Set.range e) :
    ∃ j, j ∉ Set.range e ∧ ∃ p ∈ (⋃ i, (x.curve i).range)ᶜ \ (a j).range,
      ∀ j', Disjoint (connectedComponentIn ((⋃ i, (x.curve i).range)ᶜ \ (a j).range) p)
        (a j').range := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  set U := (⋃ i, (x.curve i).range)ᶜ with hU
  let comp : Fin m → F → Set F := fun j p => connectedComponentIn (U \ (a j).range) p
  have hUo : IsOpen U :=
    (isClosed_iUnion_of_finite fun i => (x.curve i).isCompact_range.isClosed).isOpen_compl
  have hopen : ∀ j, IsOpen (U \ (a j).range) := fun j =>
    hUo.sdiff (a j).isCompact_range.isClosed
  have hxd : ∀ j ∉ Set.range e, ∀ i, Disjoint (x.curve i).range (a j).range := fun j hj i =>
    hx i ▸ ha fun h => hj ⟨i, h⟩
  have hsub : ∀ j ∉ Set.range e, (a j).range ⊆ U := fun j hj z hz h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hxd j hj i) hi hz
  have hout : ∀ j ∉ Set.range e, ¬IsPreconnected (U \ (a j).range) := fun j hj =>
    x.maximal (a j) (hxd j hj)
  -- a curve and a piece with the fewest curves inside
  let ok : Fin m × F → Prop := fun q => q.1 ∉ Set.range e ∧ q.2 ∈ U \ (a q.1).range
  let inside : Fin m × F → Set (Fin m) := fun q => {j' | (a j').range ⊆ comp q.1 q.2}
  have hexists : ∃ q, ok q := by
    obtain ⟨p, hp⟩ : (U \ (a j₀).range).Nonempty :=
      nonempty_iff_ne_empty.2 fun h => hout j₀ hj₀ (h ▸ isPreconnected_empty)
    exact ⟨(j₀, p), hj₀, hp⟩
  obtain ⟨⟨j, p⟩, ⟨hj, hp⟩, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT ok (fun q => (inside q).ncard) hexists
  refine ⟨j, hj, p, hp, fun j' => ?_⟩
  by_contra hd
  obtain ⟨z, hzW, hzd⟩ := not_disjoint_iff.1 hd
  have hz : z ∈ U \ (a j).range := connectedComponentIn_subset _ _ hzW
  have hne : j' ≠ j := fun h => hz.2 (h ▸ hzd)
  have hj' : j' ∉ Set.range e := by
    rintro ⟨i, rfl⟩
    exact hz.1 (mem_iUnion.2 ⟨i, hx i ▸ hzd⟩)
  -- the curve inside lies in the piece
  have hin : (a j').range ⊆ comp j p := by
    show _ ⊆ connectedComponentIn _ p
    rw [connectedComponentIn_eq hzW]
    exact (a j').isConnected_range.isPreconnected.subset_connectedComponentIn hzd
      fun w hw => ⟨hsub j' hj' hw, disjoint_left.1 (ha hne) hw⟩
  -- a piece of its complement which misses the first curve
  obtain ⟨q, hqj⟩ := (a j).isConnected_range.nonempty
  have hq : q ∈ U \ (a j').range := ⟨hsub j hj hqj, disjoint_left.1 (ha hne.symm) hqj⟩
  obtain ⟨p', hp', hpq⟩ : ∃ p' ∈ U \ (a j').range, p' ∉ comp j' q := by
    by_contra! h
    refine hout j' hj' ?_
    rw [Subset.antisymm h (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have hcd : Disjoint (comp j' p') (a j).range := disjoint_left.2 fun w hw hwj => by
    refine hpq ?_
    have hwq : w ∈ comp j' q :=
      (a j).isConnected_range.isPreconnected.subset_connectedComponentIn hqj
        (show (a j).range ⊆ U \ (a j').range from
          fun u hu => ⟨hsub j hj hu, disjoint_left.1 (ha hne.symm) hu⟩) hwj
    show p' ∈ connectedComponentIn _ q
    rw [connectedComponentIn_eq hwq, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hp'
  -- it reaches the curve inside, so lies in the piece
  obtain ⟨w, hw, hwd⟩ : (closure (comp j' p') ∩ (a j').range).Nonempty := by
    by_contra hempty
    have hclosed : ∀ u ∈ U, u ∈ closure (comp j' p') → u ∈ comp j' p' := fun u hu hcl => by
      have hu' : u ∈ U \ (a j').range := ⟨hu, fun h => hempty ⟨u, hcl, h⟩⟩
      obtain ⟨v, hvu, hv⟩ := mem_closure_iff.1 hcl _ (hopen j').connectedComponentIn
        (mem_connectedComponentIn hu')
      show u ∈ connectedComponentIn _ p'
      rw [connectedComponentIn_eq hv, ← connectedComponentIn_eq hvu]
      exact mem_connectedComponentIn hu'
    have hUsub : U ⊆ comp j' p' :=
      x.isCutSystem.2.isPreconnected.subset_left_of_subset_union (hopen j').connectedComponentIn
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun u hu => (em (u ∈ closure (comp j' p'))).imp (hclosed u hu) id)
        ⟨p', hp'.1, mem_connectedComponentIn hp'⟩
    exact disjoint_left.1 hcd (hUsub (hsub j hj hqj)) hqj
  obtain ⟨u, huW, hu⟩ := mem_closure_iff.1 hw _ (hopen j).connectedComponentIn (hin hwd)
  have hle : comp j' p' ⊆ comp j p := by
    show _ ⊆ connectedComponentIn _ p
    rw [connectedComponentIn_eq huW]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hu
      fun v hv => ⟨(connectedComponentIn_subset _ _ hv).1, disjoint_left.1 hcd hv⟩
  have hlt : (inside (j', p')).ncard < (inside (j, p)).ncard := by
    refine Set.ncard_lt_ncard ⟨fun i hi => Subset.trans hi hle, fun h => ?_⟩ (Set.toFinite _)
    obtain ⟨v, hv⟩ := (a j').isConnected_range.nonempty
    exact (connectedComponentIn_subset _ _ (h hin hv)).2 hv
  exact absurd (hmin (j := (j', p')) (show ok (j', p') from ⟨hj', hp'⟩) hlt.le) (not_le.2 hlt)

/-- A property of families of curves which is unchanged by renumbering, holds for a maximal cut
system and survives the addition of an innermost curve holds for every family of disjoint curves
containing the system. -/
theorem redundant_induction (x : CutVertex g F)
    {P : (l : ℕ) → (Fin l → SimpleClosedCurve (𝓡 2) F) → Prop}
    (perm : ∀ {l l'} (σ : Fin l ≃ Fin l') (a : Fin l' → SimpleClosedCurve (𝓡 2) F),
      P l' a → P l (a ∘ σ))
    (base : P g x.curve)
    (step : ∀ {l} (a : Fin l → SimpleClosedCurve (𝓡 2) F) (c : SimpleClosedCurve (𝓡 2) F)
      (e : Fin g → Fin l), (∀ i, a (e i) = x.curve i) →
        Pairwise (Disjoint on fun j => (a j).range) → (∀ j, Disjoint (a j).range c.range) →
        (∃ p ∈ (⋃ i, (x.curve i).range)ᶜ \ c.range, ∀ j,
          Disjoint (connectedComponentIn ((⋃ i, (x.curve i).range)ᶜ \ c.range) p) (a j).range) →
        P l a → P (l + 1) (Fin.snoc a c))
    {a : Fin m → SimpleClosedCurve (𝓡 2) F} (ha : Pairwise (Disjoint on fun j => (a j).range))
    {e : Fin g → Fin m} (hx : ∀ i, a (e i) = x.curve i) : P m a := by
  induction m with
  | zero =>
    obtain rfl : g = 0 := Nat.eq_zero_of_not_pos fun h => (e ⟨0, h⟩).elim0
    exact Subsingleton.elim x.curve a ▸ base
  | succ l ih =>
    have hinj : Injective e := fun i i' h =>
      x.curve_injective (by rw [← hx, ← hx, h])
    by_cases hsurj : Surjective e
    · let σ := Equiv.ofBijective e ⟨hinj, hsurj⟩
      have hσ : a = x.curve ∘ σ.symm := funext fun j => by
        rw [Function.comp_apply, ← hx]
        exact congrArg a (σ.apply_symm_apply j).symm
      exact hσ ▸ perm σ.symm _ base
    · simp only [Surjective, not_forall] at hsurj
      obtain ⟨j₀, hj₀⟩ := hsurj
      obtain ⟨j, hj, p, hp, hW⟩ := x.exists_innermost ha hx (j₀ := j₀) hj₀
      have he' : ∀ i, ∃ i', j.succAbove i' = e i := fun i =>
        Fin.exists_succAbove_eq fun h => hj ⟨i, h⟩
      choose e' he' using he'
      have hx' : ∀ i, (a ∘ j.succAbove) (e' i) = x.curve i := fun i => by
        rw [Function.comp_apply, he', hx]
      have ha' : Pairwise (Disjoint on fun q => ((a ∘ j.succAbove) q).range) := fun q q' hq =>
        ha (Fin.succAbove_right_injective.ne hq)
      have hc : ∀ q, Disjoint ((a ∘ j.succAbove) q).range (a j).range := fun q =>
        ha (Fin.succAbove_ne j q)
      have h := step (a ∘ j.succAbove) (a j) e' hx' ha' hc ⟨p, hp, fun q => hW _⟩ (ih ha' hx')
      have hσ : a = Fin.snoc (a ∘ j.succAbove) (a j) ∘
          (finSuccEquiv' j).trans (finSuccEquiv' (Fin.last l)).symm := funext fun q => by
        rcases Fin.eq_self_or_eq_succAbove j q with rfl | ⟨q, rfl⟩ <;> simp
      exact hσ ▸ perm _ _ h

end CutVertex

end Canon
