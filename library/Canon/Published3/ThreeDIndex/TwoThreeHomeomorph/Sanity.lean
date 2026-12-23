/-
Tests of the homeomorphism of a 2–3 move.
-/
import Canon.Published3.ThreeDIndex.TwoThreeHomeomorph
import Canon.Lemmas.Links3.ThreeDIndex.DoubledTetrahedron

/-!
# Tests: the homeomorphism of a 2–3 move

* Every 2–3 move between ideal triangulations has such a homeomorphism.
* Two of them agree on the tetrahedra that are kept and on the outer faces of the bipyramid. Without
  ideal vertices they are equal.
* When two tetrahedra of a triangulation are replaced by three in the same space, the identity is
  the homeomorphism of the move.
* On two copies of the figure-eight triangulation the symmetry of one copy is not the homeomorphism
  of a move on the first copy, whichever copy is turned.
* The reflection of the double of a tetrahedron, which fixes all faces, is not the homeomorphism of
  the move on the two halves.
-/

namespace Published3.TwoThreeHomeomorphSanity

open TuraevViro GluedTetrahedra

/-- A 2–3 move between ideal triangulations does not change the space. -/
theorem exists_isTwoThreeHomeomorph {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')
    (hT : ∀ t a, T.ideal t a) : ∃ h, IsTwoThreeHomeomorph m h := by
  refine ⟨(T.homeo.symm.trans (SpineCalculus.TwoThree.spaceHomeomorph m hT)).trans T'.homeo,
    fun t x hx hx' => congrArg T'.homeo ?_, fun j k y hj hk hy s hs hx hx' => congrArg T'.homeo ?_⟩
  · exact (congrArg _ (T.homeo.symm_apply_apply _)).trans
      (SpineCalculus.TwoThree.spaceHomeomorph_keep m hT t x hx hx')
  · exact (congrArg _ (T.homeo.symm_apply_apply _)).trans
      (SpineCalculus.TwoThree.spaceHomeomorph_cone m hT j k y hj hk hy hs.1 hx hx')

/-- The kept tetrahedra are mapped in only one way. -/
theorem apply_eq_of_keep {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} {m : TwoThreeMove T T'} {h h' : M ≃ₜ M'}
    (H : IsTwoThreeHomeomorph m h) (H' : IsTwoThreeHomeomorph m h')
    (t : {t : T.Tet // t ∉ Set.range m.oldTet})
    (x : TuraevViro.truncatedTetrahedron (T.ideal t.1)) :
    h (T.tetrahedronMap t.1 x) = h' (T.tetrahedronMap t.1 x) := by
  have hx : x.1 ∈ TuraevViro.truncatedTetrahedron (T'.ideal (m.keep t).1) :=
    ⟨x.2.1, fun a ha => x.2.2 a ((m.ideal_keep t a).1 ha)⟩
  exact (H.keep t x.1 x.2 hx).trans (H'.keep t x.1 x.2 hx).symm

/-- The outer faces of the bipyramid, those opposite to its equatorial vertices, are mapped in only
one way. -/
theorem apply_eq_of_outer {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} {m : TwoThreeMove T T'} {h h' : M ≃ₜ M'}
    (H : IsTwoThreeHomeomorph m h) (H' : IsTwoThreeHomeomorph m h') (j : Fin 2) (a : Fin 4)
    (ha : ¬IsPole (m.oldLabel j a)) (x : TuraevViro.truncatedTetrahedron (T.ideal (m.oldTet j)))
    (hx : x.1 a = 0) :
    h (T.tetrahedronMap (m.oldTet j) x) = h' (T.tetrahedronMap (m.oldTet j) x) := by
  obtain ⟨k, hk⟩ := (isPole_or_eq_missedNew (m.oldLabel j a)).resolve_left ha
  let y : Fin 5 → ℝ := (missedOld j).insertNth 0 fun i => x.1 ((m.oldOrder j).symm i)
  have hj : y (missedOld j) = 0 := by simp [y]
  have hy : ∀ b, y (m.oldLabel j b) = x.1 b := fun b => by simp [y, TwoThreeMove.oldLabel]
  have hk' : y (missedNew k) = 0 := by rw [← hk, hy, hx]
  have hx1 : y ∘ m.oldLabel j = x.1 := funext hy
  have hx2 : y ∘ m.newLabel k ∈ TuraevViro.truncatedTetrahedron (T'.ideal (m.newTet k)) := by
    have h0 : ∀ i, 0 ≤ y i := fun i => by
      rcases eq_or_ne i (missedOld j) with rfl | hi
      · exact hj.ge
      · rw [← m.oldLabel_oldVertex hi, hy]
        exact x.2.1.1 _
    refine ⟨⟨fun b => h0 _, ?_⟩, fun b hb => ?_⟩
    · have h1 : ∑ i, y i = ∑ b, y (m.oldLabel j b) := by
        rw [Fin.sum_univ_succAbove y (missedOld j), hj, zero_add]
        exact (Equiv.sum_comp (m.oldOrder j) fun i => y ((missedOld j).succAbove i)).symm
      have h2 : ∑ i, y i = ∑ b, y (m.newLabel k b) := by
        rw [Fin.sum_univ_succAbove y (missedNew k), hk', zero_add]
        exact (Equiv.sum_comp (m.newOrder k) fun i => y ((missedNew k).succAbove i)).symm
      exact (h2.symm.trans h1).trans ((Finset.sum_congr rfl fun b _ => hy b).trans x.2.1.2)
    · show y (m.newLabel k b) ≤ 2 / 3
      rcases eq_or_ne (m.newLabel k b) (missedOld j) with hi | hi
      · rw [hi, hj]
        norm_num
      · rw [← m.oldLabel_oldVertex hi, hy]
        exact x.2.2 _ ((m.ideal_bipyramid j _ k b (m.oldLabel_oldVertex hi).symm).1 hb)
  have hx3 : y ∘ m.oldLabel j ∈ TuraevViro.truncatedTetrahedron (T.ideal (m.oldTet j)) := hx1 ▸ x.2
  rw [show x = ⟨y ∘ m.oldLabel j, hx3⟩ from Subtype.ext hx1.symm]
  have key := fun g (G : IsTwoThreeHomeomorph m g) =>
    G.cone j k y hj hk' hx3 1 ⟨zero_le_one, le_rfl⟩
  simp only [AffineMap.lineMap_apply_one] at key
  exact (key h H hx3 hx2).trans (key h' H' hx3 hx2).symm

/-- The bipyramid of two tetrahedra is a cone on its outer faces. -/
theorem exists_lineMap_eq {w : Fin 5 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 5)) {j : Fin 2}
    (hj : w (missedOld j) = 0) : ∃ k, ∃ y, ∃ s ∈ Set.Icc (0 : ℝ) 1, y ∈ stdSimplex ℝ (Fin 5) ∧
      y (missedOld j) = 0 ∧ y (missedNew k) = 0 ∧
        AffineMap.lineMap ![0, 1 / 3, 1 / 3, 1 / 3, 0] y s = w := by
  obtain ⟨h0, h1⟩ := hw
  obtain ⟨k, hk⟩ := Finite.exists_min fun k => w (missedNew k)
  set μ := w (missedNew k) with hμ
  have hk1 : μ ≤ w 1 := hk 0
  have hk2 : μ ≤ w 2 := hk 1
  have hk3 : μ ≤ w 3 := hk 2
  have h2 : 0 ≤ μ := h0 _
  have h3 := h0 0
  have h4 := h0 4
  rw [Fin.sum_univ_five] at h1
  rcases eq_or_ne (1 - 3 * μ) 0 with h | h
  · refine ⟨0, Pi.single 2 1, 0, by simp, single_mem_stdSimplex ℝ 2, ?_, by simp [missedNew], ?_⟩
    · fin_cases j <;> simp [missedOld]
    · rw [AffineMap.lineMap_apply_zero]
      funext i
      fin_cases i <;> simp <;> linarith
  · have h5 : 0 < 1 - 3 * μ := lt_of_le_of_ne (by linarith) h.symm
    refine ⟨k, fun i => (w i - if i = 0 ∨ i = 4 then 0 else μ) / (1 - 3 * μ), 1 - 3 * μ,
      ⟨h5.le, by linarith⟩, ⟨fun i => div_nonneg ?_ h5.le, ?_⟩, ?_, ?_, ?_⟩
    · fin_cases i <;> simp [hk1, hk2, hk3, h3, h4]
    · simp [Fin.sum_univ_five]
      field_simp
      linarith
    · fin_cases j <;> simp_all [missedOld]
    · fin_cases k <;> simp_all [missedNew]
    · funext i
      rw [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply]
      fin_cases i <;> simp [mul_sub, mul_div_cancel₀ _ h] <;> ring

/-- Without ideal vertices there is only one homeomorphism of a 2–3 move. -/
theorem eq_of_not_ideal {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} {m : TwoThreeMove T T'} {h h' : M ≃ₜ M'}
    (hT : ∀ t a, ¬T.ideal t a) (H : IsTwoThreeHomeomorph m h) (H' : IsTwoThreeHomeomorph m h') :
    h = h' := by
  have hT' : ∀ k a, ¬T'.ideal (m.newTet k) a := fun k a ha => by
    obtain ⟨j, hj⟩ : ∃ j, m.newLabel k a ≠ missedOld j := by
      by_contra! h
      exact absurd ((h 0).symm.trans (h 1)) (by decide)
    exact hT _ _ ((m.ideal_bipyramid j _ k a (m.oldLabel_oldVertex hj).symm).1 ha)
  ext z
  obtain ⟨⟨t, x⟩, rfl⟩ := (T.homeo.surjective.comp Quot.mk_surjective) z
  by_cases ht : t ∈ Set.range m.oldTet
  · obtain ⟨j, rfl⟩ := ht
    obtain ⟨k, y, s, hs, hy, hj, hk, hxy⟩ := exists_lineMap_eq (j := j)
      (w := (missedOld j).insertNth 0 fun i => x.1 ((m.oldOrder j).symm i)) (by
        refine ⟨(Fin.forall_iff_succAbove (missedOld j)).2 ⟨by simp, fun i => ?_⟩, ?_⟩
        · simpa using x.2.1.1 _
        · rw [Fin.sum_univ_succAbove _ (missedOld j)]
          simpa using (Equiv.sum_comp (m.oldOrder j).symm x.1).trans x.2.1.2) (by simp)
    have hx : AffineMap.lineMap ![0, 1 / 3, 1 / 3, 1 / 3, 0] y s ∘ m.oldLabel j = x.1 := by
      rw [hxy]
      funext a
      simp [TwoThreeMove.oldLabel]
    have hx' : AffineMap.lineMap ![1 / 2, 0, 0, 0, 1 / 2] y s ∘ m.newLabel k ∈
        TuraevViro.truncatedTetrahedron (T'.ideal (m.newTet k)) := by
      have h1 : (![1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) ∈ stdSimplex ℝ (Fin 5) :=
        ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_five]; norm_num⟩
      have h2 := (convex_stdSimplex ℝ (Fin 5)).lineMap_mem h1 hy hs
      refine SpineCalculus.TwoThree.comp_newLabel_mem h2 ?_ fun a ha => absurd ha (hT' k a)
      rw [AffineMap.pi_lineMap_apply, hk]
      fin_cases k <;> simp [missedNew]
    have hy' : y ∘ m.oldLabel j ∈ TuraevViro.truncatedTetrahedron (T.ideal (m.oldTet j)) :=
      SpineCalculus.TwoThree.comp_oldLabel_mem hy hj fun a ha => absurd ha (hT _ a)
    have h1 := (H.cone j k y hj hk hy' s hs (hx ▸ x.2) hx').trans
      (H'.cone j k y hj hk hy' s hs (hx ▸ x.2) hx').symm
    simp only [hx] at h1
    exact h1
  · exact apply_eq_of_keep H H' ⟨t, ht⟩ x

/-- If two tetrahedra of a triangulation are replaced by three in the same space, then the identity
is the homeomorphism of this move. -/
theorem isTwoThreeHomeomorph_refl {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (B : SpineCalculus.Bipyramid T) (hT : ∀ t a, T.ideal t a) :
    IsTwoThreeHomeomorph (B.twoThreeMove hT) (Homeomorph.refl M) :=
  ⟨B.subdivide_keep hT, fun j k y hj hk hy _ hs => B.subdivide_cone hT j k y hj hk hy hs.1⟩

/-- The symmetry of one of two copies of the figure-eight triangulation is not the homeomorphism of
the move on the first copy. -/
theorem not_isTwoThreeHomeomorph_turn (c : Bool) :
    ¬IsTwoThreeHomeomorph TwoCopies.move (TwoCopies.turn c) := by
  intro H
  have H' := isTwoThreeHomeomorph_refl TwoCopies.bipyramid fun _ _ => trivial
  cases c
  · exact TwoCopies.turn_sidePoint_ne
      (apply_eq_of_outer H H' 0 1 (by unfold IsPole; decide) TwoCopies.sidePoint rfl)
  · exact TwoCopies.turn_insidePoint_ne true
      (apply_eq_of_keep H H' ⟨(true, false), by decide⟩ TwoCopies.insidePoint)

/-- The reflection of the double of a tetrahedron is not the homeomorphism of the move on the two
halves. -/
theorem not_isTwoThreeHomeomorph_reflection :
    ¬IsTwoThreeHomeomorph Double.move Double.reflection := by
  intro H
  let y : Fin 5 → ℝ := ![1 / 3, 0, 1 / 3, 1 / 3, 0]
  let x : Fin 5 → ℝ := ![1 / 6, 1 / 6, 1 / 3, 1 / 3, 0]
  let x' : Fin 5 → ℝ := ![5 / 12, 0, 1 / 6, 1 / 6, 1 / 4]
  have ex : AffineMap.lineMap ![0, 1 / 3, 1 / 3, 1 / 3, 0] y (1 / 2 : ℝ) = x := by
    funext i
    fin_cases i <;> norm_num [AffineMap.lineMap_apply, x, y]
  have ex' : AffineMap.lineMap ![1 / 2, 0, 0, 0, 1 / 2] y (1 / 2 : ℝ) = x' := by
    funext i
    fin_cases i <;> norm_num [AffineMap.lineMap_apply, x', y]
  have h0 : ∀ v ∈ ({y, x, x'} : Set (Fin 5 → ℝ)), (∀ i, 0 ≤ v i ∧ v i ≤ 2 / 3) ∧ ∑ i, v i = 1 := by
    rintro v (rfl | rfl | rfl) <;> exact ⟨fun i => by fin_cases i <;> norm_num [y, x, x'],
      by norm_num [Fin.sum_univ_succ, y, x, x']⟩
  have hold (v) (hv : v ∈ ({y, x, x'} : Set (Fin 5 → ℝ))) (h4 : v 4 = 0) :=
    SpineCalculus.TwoThree.comp_oldLabel_mem (m := Double.move) (j := 0)
      ⟨fun i => ((h0 v hv).1 i).1, (h0 v hv).2⟩ h4 (I := fun _ => True) fun _ _ => ((h0 v hv).1 _).2
  have hx := hold x (.inr (.inl rfl)) rfl
  have hx' := h0 x' (.inr (.inr rfl))
  have key := fun g (G : IsTwoThreeHomeomorph Double.move g) =>
    G.cone 0 0 y rfl rfl (hold y (.inl rfl) rfl) (1 / 2) (by norm_num)
  simp only [ex, ex'] at key
  replace key := fun g G => key g G hx (SpineCalculus.TwoThree.comp_newLabel_mem
    ⟨fun i => (hx'.1 i).1, hx'.2⟩ rfl fun _ _ => (hx'.1 _).2)
  have h := eq_of_mk_eq (fun a => ?_) ((key _ H).trans
    (key _ (isTwoThreeHomeomorph_refl Double.bipyramid fun _ _ => trivial)).symm).symm
  · exact Bool.not_ne_self (Double.move.oldTet 0) (congrArg Sigma.fst h)
  · have h4 := Double.move.oldLabel_ne 0 a
    show x (Double.move.oldLabel 0 a) ≠ 0
    generalize Double.move.oldLabel 0 a = i at h4
    fin_cases i <;> simp_all [x, missedOld]

end Published3.TwoThreeHomeomorphSanity
