/-
Tests for the two flat graph claspers.
-/
import Canon.Clasper.BasicClasper
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.YTree
import Canon.Manifold3.FiniteType
import Canon.Published2.GraphClasper.Standard

/-!
# Tests for the flat graph claspers with one edge and with one node

The surfaces are connected.  With leaves alone they are a basic clasper and a Y-graph; the Y-graph
is the flat one of the library, and the edge with two disk-leaves is the standard tree clasper of
degree one.  The centre of an end of an edge lies on the disk-leaf there, and in the hole of the
leaf there.  Vertical lines through the centres may run through the claspers, whatever the kinds of
their ends.
-/

namespace Published2.GraphClasper.StandardSanity

open Clasper Set
open scoped Manifold ContDiff

variable {l d : ℕ} {γ : Set (ℝ × ℂ)}

/-- The midpoint of the chord at slot `0` lies in the standard annulus. -/
theorem two_mem_stdAnnulus : ((0 : ℝ), (2 : ℂ)) ∈ stdAnnulus :=
  ⟨two_mem_stdDisc, by
    show 1 / 2 ≤ ‖(2 : ℂ)‖
    norm_num⟩

section Chord

variable {e : Fin l ⊕ Fin d ≃ Bool} {hl : ∀ i, ∀ p ∈ leafDomain, bandEnd (e (.inl i)) p ∉ γ}
  {hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, bandEnd (e (.inr i)) p ∈ γ ↔ p.2 ∈ F}

/-- A disk-leaf contains the centre of its end of the edge; the two centres are `0` and `26 / 5`. -/
theorem centre_mem_diskLeaf_chord (i : Fin d) :
    ((0 : ℝ), if e (.inr i) then (26 / 5 : ℂ) else 0) ∈ (chord e γ hl hd).diskLeaf i := by
  refine ⟨(0, 0), zero_mem_stdDisc, ?_⟩
  cases h : e (.inr i) <;> simp [bandEnd, stdFlip_false]

/-- The vertical line through the centre of an end of the edge runs through the hole of the leaf
there. -/
theorem centre_notMem_leaf_chord (i : Fin l) (h : ℝ) :
    (h, if e (.inl i) then (26 / 5 : ℂ) else 0) ∉ (chord e γ hl hd).leaf i := by
  rintro ⟨p, hp, h⟩
  have h2 : p.2 = 0 := by
    have h3 := congrArg Prod.snd h
    cases h1 : e (.inl i) <;> simpa [bandEnd, stdFlip_false, h1] using h3
  have h4 := hp.2
  rw [h2, norm_zero] at h4
  norm_num at h4

/-- The surface is connected. -/
theorem isConnected_chord : IsConnected (chord e γ hl hd).carrier := by
  have hband : IsPreconnected stdBand := convex_stdBand.isPreconnected
  have hcont : ∀ b, Continuous (bandEnd b) := by
    rintro (_ | _)
    · exact continuous_id
    · exact contMDiff_stdFlip_false.continuous
  have htwo : ∀ b, bandEnd b (0, 2) ∈ stdBand := by
    rintro (_ | _)
    · exact two_mem_stdBand
    · exact stdFlip_mem_stdBand false two_mem_stdBand
  have hpiece : ∀ b, ∀ P : Set (ℝ × ℂ), IsPreconnected P → ((0 : ℝ), (2 : ℂ)) ∈ P →
      IsPreconnected (stdBand ∪ bandEnd b '' P) := fun b P hP h2 =>
    IsPreconnected.union _ (htwo b) (mem_image_of_mem _ h2) hband
      (hP.image _ (hcont b).continuousOn)
  have hb : stdBand ⊆ (chord e γ hl hd).carrier := fun p hp => Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), hp⟩)
  refine ⟨⟨_, hb two_mem_stdBand⟩, isPreconnected_of_forall (0, 2) ?_⟩
  rintro p (((hp | hp) | hp) | hp)
  · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    exact ⟨_, union_subset hb fun q hq => Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩))),
      Or.inl two_mem_stdBand, Or.inr hp, hpiece _ _ isPreconnected_stdAnnulus two_mem_stdAnnulus⟩
  · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    exact ⟨_, union_subset hb fun q hq => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hq⟩))),
      Or.inl two_mem_stdBand, Or.inr hp, hpiece _ _ convex_stdDisc.isPreconnected two_mem_stdDisc⟩
  · obtain ⟨v, -⟩ := mem_iUnion.1 hp
    exact Fin.elim0 v
  · obtain ⟨_, hp'⟩ := mem_iUnion.1 hp
    exact ⟨_, hb, two_mem_stdBand, hp', hband⟩

end Chord

/-- With two leaves the clasper is a basic clasper. -/
theorem isBasic_chord (e : Fin 2 ⊕ Fin 0 ≃ Bool)
    (hl : ∀ i, ∀ p ∈ leafDomain, bandEnd (e (.inl i)) p ∉ (∅ : Set (ℝ × ℂ)))
    (hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, bandEnd (e (.inr i)) p ∈ (∅ : Set (ℝ × ℂ)) ↔ p.2 ∈ F) :
    (chord e ∅ hl hd).IsBasic :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- With two disk-leaves the clasper is the standard tree clasper of degree one of the library. -/
theorem chord_eq_edgeTree (hγ : ∀ i : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (.inr (.inl i)) p ∈ γ ↔ p.2 ∈ F)
    (hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, bandEnd (finTwoEquiv i) p ∈ γ ↔ p.2 ∈ F) :
    chord ((Equiv.emptySum (Fin 0) (Fin 2)).trans finTwoEquiv) γ (fun i => i.elim0) hd =
      edgeTree γ hγ := by
  have h : (fun i => bandEnd (finTwoEquiv i) '' stdDisc) =
      fun i : Fin 2 => exChart (.inr (.inl i)) '' stdDisc := by
    funext i
    fin_cases i <;> rfl
  unfold chord edgeTree
  congr
  exact funext fun i => i.elim0

/-- The two vertical lines through the centres of the ends are in position for the clasper with one
edge, whatever its ends are. -/
theorem stdLines_chord (e : Fin l ⊕ Fin d ≃ Bool) :
    (∀ i, ∀ p ∈ leafDomain, bandEnd (e (.inl i)) p ∉ stdLines) ∧
      ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
        ∀ p ∈ diskLeafDomain, bandEnd (e (.inr i)) p ∈ stdLines ↔ p.2 ∈ F := by
  have h : ∀ b p, p ∈ diskLeafDomain → (bandEnd b p ∈ stdLines ↔ p.2 = 0) := fun b p hp => by
    have h1 : bandEnd b p ∈ stdLines ↔ p.2 = 0 ∨ p.2 = 26 / 5 := by
      cases b
      · rfl
      · show (stdFlip false p).2 = 0 ∨ (stdFlip false p).2 = 26 / 5 ↔ _
        rw [stdFlip_false, sub_eq_zero, sub_eq_self, or_comm, eq_comm (a := (26 / 5 : ℂ))]
    rw [h1, or_iff_left]
    intro h2
    rcases hp with hp | hp
    · have h3 := hp.2
      rw [h2] at h3
      norm_num at h3
    · have h3 := hp.2.2.1
      rw [h2] at h3
      norm_num at h3
  refine ⟨fun i p hp hp' => ?_, fun i => ⟨{0}, by simp, fun p hp => by simp [h _ p hp]⟩⟩
  have h1 := hp.2
  rw [(h _ p hp.1).1 hp', norm_zero] at h1
  norm_num at h1

section Star

variable {e : Fin l ⊕ Fin d ≃ Fin 3} {hl : ∀ i, ∀ p ∈ leafDomain, outerEnd (e (.inl i)) p ∉ γ}
  {hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, outerEnd (e (.inr i)) p ∈ γ ↔ p.2 ∈ F}
  {hn : ∀ p ∈ nodeDomain, p ∉ γ}

/-- A disk-leaf contains the centre of the outer end of its edge, at distance `26 / 5` from the node
in the direction of the edge. -/
theorem centre_mem_diskLeaf_star (i : Fin d) :
    ((0 : ℝ), 26 / 5 * slotDir (e (.inr i))) ∈ (star e γ hl hd hn).diskLeaf i := by
  refine ⟨(0, 0), zero_mem_stdDisc, ?_⟩
  simp [outerEnd, slotRot, stdFlip_false, mul_comm]

/-- The vertical line through the centre of the outer end of an edge runs through the hole of the
leaf there. -/
theorem centre_notMem_leaf_star (i : Fin l) (h : ℝ) :
    (h, 26 / 5 * slotDir (e (.inl i))) ∉ (star e γ hl hd hn).leaf i := by
  rintro ⟨p, hp, h⟩
  have h2 : slotDir (e (.inl i)) * p.2 = 0 := by
    have h3 : slotDir (e (.inl i)) * (stdFlip false p).2 = 26 / 5 * slotDir (e (.inl i)) :=
      congrArg Prod.snd h
    rw [stdFlip_false] at h3
    linear_combination -h3
  have h3 : ‖p.2‖ = 0 := by
    rw [← one_mul ‖p.2‖, ← norm_slotDir (e (.inl i)), ← norm_mul, h2, norm_zero]
  have h4 := hp.2
  rw [h3] at h4
  norm_num at h4

/-- The surface is connected. -/
theorem isConnected_star : IsConnected (star e γ hl hd hn).carrier := by
  have hrot : ∀ k, Continuous (slotRot k) := fun k =>
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hcont : ∀ k, Continuous (outerEnd k) := fun k =>
    (hrot k).comp contMDiff_stdFlip_false.continuous
  have hdisc : ∀ k, IsPreconnected (stdDisc ∪ slotRot k '' stdBand) := fun k =>
    IsPreconnected.union (slotRot k (0, 2)) (stdDisc_mem_of_norm_le_two (by
      rw [norm_mul, norm_slotDir, Complex.norm_ofNat, one_mul]))
      (mem_image_of_mem _ two_mem_stdBand) convex_stdDisc.isPreconnected
      (convex_stdBand.isPreconnected.image _ (hrot k).continuousOn)
  have hpiece : ∀ k, ∀ P : Set (ℝ × ℂ), IsPreconnected P → ((0 : ℝ), (2 : ℂ)) ∈ P →
      IsPreconnected (stdDisc ∪ slotRot k '' stdBand ∪ outerEnd k '' P) := fun k P hP h2 =>
    IsPreconnected.union (outerEnd k (0, 2))
      (Or.inr (mem_image_of_mem _ (stdFlip_mem_stdBand false two_mem_stdBand)))
      (mem_image_of_mem _ h2) (hdisc k) (hP.image _ (hcont k).continuousOn)
  have hn' : stdDisc ⊆ (star e γ hl hd hn).carrier := fun p hp =>
    Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), hp⟩))
  have hb : ∀ k, slotRot k '' stdBand ⊆ (star e γ hl hd hn).carrier := fun k p hp =>
    Or.inr (mem_iUnion.2 ⟨k, hp⟩)
  refine ⟨⟨_, hn' zero_mem_stdDisc⟩, isPreconnected_of_forall (0, 0) ?_⟩
  rintro p (((hp | hp) | hp) | hp)
  · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    exact ⟨_, union_subset (union_subset hn' (hb _)) fun q hq =>
      Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩))), Or.inl (Or.inl zero_mem_stdDisc), Or.inr hp,
      hpiece _ _ isPreconnected_stdAnnulus two_mem_stdAnnulus⟩
  · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
    exact ⟨_, union_subset (union_subset hn' (hb _)) fun q hq =>
      Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hq⟩))), Or.inl (Or.inl zero_mem_stdDisc), Or.inr hp,
      hpiece _ _ convex_stdDisc.isPreconnected two_mem_stdDisc⟩
  · obtain ⟨_, hp'⟩ := mem_iUnion.1 hp
    exact ⟨_, hn', zero_mem_stdDisc, hp', convex_stdDisc.isPreconnected⟩
  · obtain ⟨k, hp'⟩ := mem_iUnion.1 hp
    exact ⟨_, union_subset hn' (hb k), Or.inl zero_mem_stdDisc, Or.inr hp', hdisc k⟩

end Star

/-- With three leaves the clasper is a Y-graph. -/
theorem isYGraph_star (e : Fin 3 ⊕ Fin 0 ≃ Fin 3)
    (hl : ∀ i, ∀ p ∈ leafDomain, outerEnd (e (.inl i)) p ∉ γ)
    (hd : ∀ i, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, outerEnd (e (.inr i)) p ∈ γ ↔ p.2 ∈ F)
    (hn : ∀ p ∈ nodeDomain, p ∉ γ) : (star e γ hl hd hn).IsYGraph :=
  ⟨rfl, rfl, rfl, isConnected_star⟩

/-- The Y-graph with its leaves in the order of the edges is the flat Y-clasper of the library. -/
theorem star_eq_flatY (hl : ∀ i, ∀ p ∈ leafDomain, outerEnd i p ∉ γ) (hn : ∀ p ∈ nodeDomain, p ∉ γ) :
    star (Equiv.sumEmpty (Fin 3) (Fin 0)) γ hl (fun i => i.elim0) hn = flatY γ hl hn := by
  unfold star flatY
  congr
  exact funext fun i => i.elim0

end Published2.GraphClasper.StandardSanity
