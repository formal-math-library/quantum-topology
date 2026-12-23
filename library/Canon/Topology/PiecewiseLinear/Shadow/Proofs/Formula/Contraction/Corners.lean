/-
The two ends of a corner.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Legs

/-!
# The two ends of a corner

The triangles of a corner follow one another deterministically, so a corner that starts at a germ
ends at one germ only, in one triangle.  So the listing at one germ of a corner gives that at the
other, and the listings of two frames at the germs of a vertex differ by the same permutations.

## Main results

* `Geometry.SimplicialComplex.sameCorner_unique`: the other end of a corner.
* `Geometry.SimplicialComplex.GermFrame.side_pair`, `GermFrame.side_quad`: any frame lists the
  corners of another in the same way.
-/

open Set

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- One step of a walk round a corner at `w`. -/
private def CornerStep (T : SimplicialComplex ℝ E) (w : E) (s t : E × E) : Prop :=
  T.IsOrderedFace ![w, s.1, s.2] ∧ t.1 = s.2 ∧ ¬T.IsSingularEdge w t.1 ∧
    T.IsOrderedFace ![w, t.1, t.2] ∧ t.2 ≠ s.1

private theorem cornerStep_rightUnique {w : E} : Relator.RightUnique (CornerStep T w) := by
  rintro ⟨p, q⟩ ⟨q₁, r⟩ ⟨q₂, r'⟩ ⟨h₀, h₁, hns, hr, hrp⟩ ⟨-, h₂, -, hr', hrp'⟩
  dsimp only at h₀ h₁ hns hr hrp h₂ hr' hrp'
  subst q₁ q₂
  obtain ⟨hwp, hwq, hpq, hf⟩ := isOrderedFace_triple.1 h₀
  obtain ⟨-, hwr, hqr, hfr⟩ := isOrderedFace_triple.1 hr
  obtain ⟨-, hwr', hqr', hfr'⟩ := isOrderedFace_triple.1 hr'
  have card3 : ∀ {x y : E}, w ≠ x → w ≠ y → x ≠ y → ({w, x, y} : Finset E).card = 3 :=
    fun {x y} h₁ h₂ h₃ => by simp [Finset.card_insert_of_notMem, h₁, h₂, h₃]
  have hne : ({w, p, q} : Finset E) ≠ {w, q, r} := fun e => by
    have : p ∈ ({w, q, r} : Finset E) := e ▸ by simp
    simp [hwp.symm, hpq, Ne.symm hrp] at this
  rcases eq_or_eq_of_not_isSingularEdge hwq hns hne ⟨hf, card3 hwp hwq hpq, by simp, by simp⟩
    ⟨hfr', card3 hwq hwr' hqr', by simp, by simp⟩ ⟨hfr, card3 hwq hwr hqr, by simp, by simp⟩
    with e | e
  · have : r' ∈ ({w, p, q} : Finset E) := e ▸ by simp
    simp [hwr'.symm, hrp', hqr'.symm] at this
  · have : r' ∈ ({w, q, r} : Finset E) := e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hwr'.symm, hqr'.symm, false_or] at this
    rw [this]

private theorem CornerWalk.steps {w a y p q : E} (h₀ : T.IsOrderedFace ![w, a, y])
    (h : CornerWalk T w a y p q) : Relation.ReflTransGen (CornerStep T w) (a, y) (p, q) := by
  induction h with
  | refl => exact .refl
  | step hw hns hr hrp ih => exact ih.tail ⟨hw.isOrderedFace h₀, rfl, hns, hr, hrp⟩

/-- **A corner has one other end.** -/
theorem sameCorner_unique {w a y b z b' z' : E} (ha : T.IsSingularEdge w a)
    (h₀ : T.IsOrderedFace ![w, a, y]) (hb : T.IsSingularEdge w b) (hb' : T.IsSingularEdge w b')
    (hab : a ≠ b) (hab' : a ≠ b') (hz : T.IsOrderedFace ![w, b, z])
    (hz' : T.IsOrderedFace ![w, b', z']) (h : T.SameCorner w {w, a, y} {w, b, z})
    (h' : T.SameCorner w {w, a, y} {w, b', z'}) : b = b' ∧ z = z' := by
  have last : ∀ {b z : E}, T.IsSingularEdge w b → a ≠ b → T.IsOrderedFace ![w, b, z] →
      T.SameCorner w {w, a, y} {w, b, z} → CornerWalk T w a y z b := by
    intro b z hb hab hz h
    obtain ⟨p, q, hw, e⟩ := CornerWalk.exists_of_sameCorner ha h₀ h
    obtain ⟨hwb, hwz, hbz, -⟩ := isOrderedFace_triple.1 hz
    obtain ⟨hwp, hwq, hpq, -⟩ := isOrderedFace_triple.1 (hw.isOrderedFace h₀)
    have hbq : b = p ∨ b = q := by
      have : b ∈ ({w, p, q} : Finset E) := e ▸ by simp
      simpa [hwb.symm] using this
    have hzq : z = p ∨ z = q := by
      have : z ∈ ({w, p, q} : Finset E) := e ▸ by simp
      simpa [hwz.symm] using this
    rcases hbq with rfl | rfl
    · cases hw with
      | refl => exact absurd rfl hab
      | step _ hns _ _ => exact absurd hb hns
    · obtain rfl : z = p := hzq.resolve_right hbz.symm
      exact hw
  have end_ : ∀ {b z b' z' : E}, T.IsSingularEdge w b →
      Relation.ReflTransGen (CornerStep T w) (z, b) (z', b') → b = b' ∧ z = z' := by
    intro b z b' z' hb hst
    rcases hst.cases_head with e | ⟨c, ⟨-, hc, hns, -⟩, -⟩
    · exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
    · exact absurd (show T.IsSingularEdge w c.1 by rw [hc]; exact hb) hns
  rcases Relation.ReflTransGen.total_of_right_unique cornerStep_rightUnique
      ((last hb hab hz h).steps h₀) ((last hb' hab' hz' h').steps h₀) with e | e
  · exact end_ hb e
  · exact (end_ hb' e).imp Eq.symm Eq.symm

/-- A corner read backwards. -/
theorem SameCorner.symm {w : E} {s t : Finset E} (h : T.SameCorner w s t) :
    T.SameCorner w t s := by
  induction h with
  | refl => exact .refl
  | @tail u v _ hst ih =>
    obtain ⟨h₁, h₂, h₃, h₄, z, hz, hz'⟩ := hst
    exact .head ⟨h₂, h₁, h₄, h₃, z, by rwa [Finset.inter_comm], hz'⟩ ih

/-- The side of a germ in any frame is a side in another. -/
theorem GermFrame.side_mem (F G : T.GermFrame) {w x : E} (h : T.IsSingularEdge w x) (i : Fin 3) :
    G.side w x i ∈ Set.range (F.side w x) :=
  ((F.side_spec w x h).2 _).1 ((G.side_spec w x h).2 _ |>.2 ⟨i, rfl⟩)

/-- At a vertex of valence two the listing at the first germ gives that at the second. -/
theorem GermFrame.side_pair (F G : T.GermFrame) {w : E} (hw : (T.branches w).ncard = 2)
    {p q : Fin 2} (hp : G.pairNumbering w 0 = F.pairNumbering w p)
    (hq : G.pairNumbering w 1 = F.pairNumbering w q) {i j : Fin 3}
    (h : F.side w (F.pairNumbering w p) i = G.side w (G.pairNumbering w 0) j) :
    F.side w (F.pairNumbering w q) i.rev = G.side w (G.pairNumbering w 1) j.rev := by
  have hs : ∀ i, T.IsSingularEdge w (F.pairNumbering w i) := fun i =>
    (F.pair_spec w hw).1.subset ⟨i, rfl⟩
  have hi := injective_of_range_ncard _ (F.pair_spec w hw).1 hw
  have hpq : p ≠ q := fun e => (injective_of_range_ncard _ (G.pair_spec w hw).1 hw).ne
    (by decide : (0 : Fin 2) ≠ 1) (by rw [hp, hq, e])
  have hF : T.SameCorner w {w, F.pairNumbering w p, F.side w (F.pairNumbering w p) i}
      {w, F.pairNumbering w q, F.side w (F.pairNumbering w q) i.rev} := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
      exact (by decide : ∀ p q : Fin 2, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) p q hpq
    · exact (F.pair_spec w hw).2 i
    · have e := ((F.pair_spec w hw).2 i.rev).symm
      rwa [Fin.rev_rev] at e
  have hG := (G.pair_spec w hw).2 j
  have hg := G.isOrderedFace_side (x := G.pairNumbering w 1) (hq ▸ hs q) j.rev
  rw [← h, hp, hq] at hG
  rw [hq] at hg
  rw [hq]
  exact (sameCorner_unique (hs p) (F.isOrderedFace_side (hs p) i) (hs q) (hs q) (hi.ne hpq)
    (hi.ne hpq) (F.isOrderedFace_side (hs q) _) hg hF hG).2

/-- At a true vertex the listings follow the numbering. -/
theorem GermFrame.side_quad (F G : T.GermFrame) {w : E} (hw : (T.branches w).ncard = 4)
    {σ : Fin 4 → Fin 4} (hσ : ∀ p, G.quadNumbering w p = F.quadNumbering w (σ p)) (p : Fin 4)
    {i j : Fin 3} (h : planarTarget (σ p) i = σ (planarTarget p j)) :
    G.side w (G.quadNumbering w p) j = F.side w (F.quadNumbering w (σ p)) i := by
  have hs : ∀ i, T.IsSingularEdge w (F.quadNumbering w i) := fun i =>
    (F.quad_spec w hw).1.subset ⟨i, rfl⟩
  have hi := injective_of_range_ncard _ (F.quad_spec w hw).1 hw
  have hn : ∀ p i, planarTarget p i ≠ p := by decide
  have back : ∀ p i, ∃ j, planarTarget (planarTarget p i) j = p := by decide
  obtain ⟨i', hi'⟩ := back (σ p) i
  obtain ⟨j', hj'⟩ := back p j
  have hF := (F.quad_spec w hw).2 _ _ i i' rfl hi'
  have hG := (G.quad_spec w hw).2 _ _ j j' rfl hj'
  rw [h] at hF
  rw [hσ p, hσ (planarTarget p j)] at hG
  have hg : ∀ p j, T.IsOrderedFace ![w, F.quadNumbering w (σ p),
      G.side w (F.quadNumbering w (σ p)) j] := fun p j => G.isOrderedFace_side (hs _) j
  have hne : F.quadNumbering w (σ (planarTarget p j)) ≠ F.quadNumbering w (σ p) := by
    rw [← h]
    exact hi.ne (hn _ _)
  rw [hσ p]
  have e₂ : G.side w (F.quadNumbering w (σ p)) j = F.side w (F.quadNumbering w (σ p)) i := by
    obtain ⟨l, hl⟩ := F.side_mem G (hs (σ p)) j
    have hl' := (F.quad_spec w hw).2 (σ p) (planarTarget (σ p) l) l
      ((back (σ p) l).choose) rfl (back (σ p) l).choose_spec
    rw [hl] at hl'
    obtain ⟨e, -⟩ := sameCorner_unique (hs (σ p)) (hg p j) (hs _) (hs _)
      (hi.ne (hn _ _).symm) hne.symm (F.isOrderedFace_side (hs _) _) (hg _ j') hl' hG
    rw [← h] at e
    have hinj : ∀ p, Function.Injective (planarTarget p) := by decide
    rw [← hl, hinj _ (hi e)]
  exact e₂

end Geometry.SimplicialComplex

end
