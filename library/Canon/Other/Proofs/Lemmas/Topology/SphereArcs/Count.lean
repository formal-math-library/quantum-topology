import Canon.Other.Proofs.Lemmas.Topology.SphereArcs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting the regions left by arcs between pieces of the sphere

Finitely many disjoint connected closed pieces of the sphere that separate nothing are joined by
finitely many disjoint arcs. Adding the arcs one at a time shows Euler's formula: the regions are
one more than the arcs and the joined parts less the pieces; and the regions that meet several
parts are few: summed over the regions, the parts at each beyond the first are at most the parts
beyond the first.

## Main definitions

* `Canon.Sphere2.ArcSystem`: pieces and arcs; `Canon.Sphere2.ArcSystem.part`: the joined parts.

## Main results

* `Canon.Sphere2.ArcSystem.exists_count`: the count.
* `Canon.Sphere2.ArcSystem.isPreconnected_frontier_of_subset`: a region at one part only.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon.Sphere2

/-- Disjoint connected closed pieces of the sphere that together separate nothing, and disjoint
arcs between them. -/
structure ArcSystem (V E : Type*) where
  /-- The pieces. -/
  piece : V → Set Sphere2
  /-- The arcs, parametrised by the unit interval. -/
  arc : E → ℝ → Sphere2
  /-- The piece at the beginning of an arc. -/
  first : E → V
  /-- The piece at the end of an arc. -/
  last : E → V
  isClosed_piece : ∀ v, IsClosed (piece v)
  isPreconnected_piece : ∀ v, IsPreconnected (piece v)
  piece_nonempty : ∀ v, (piece v).Nonempty
  piece_disjoint : Pairwise (Disjoint on piece)
  isPreconnected_compl : IsPreconnected (⋃ v, piece v)ᶜ
  compl_nonempty : (⋃ v, piece v)ᶜ.Nonempty
  continuousOn_arc : ∀ e, ContinuousOn (arc e) (Icc 0 1)
  injOn_arc : ∀ e, InjOn (arc e) (Icc 0 1)
  arc_zero : ∀ e, arc e 0 ∈ piece (first e)
  arc_one : ∀ e, arc e 1 ∈ piece (last e)
  arc_notMem : ∀ e v, ∀ t ∈ Ioo (0 : ℝ) 1, arc e t ∉ piece v
  arc_ne : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, arc e t ≠ arc e' s

namespace ArcSystem

variable {V E : Type*} (G : ArcSystem V E)

/-- The pieces with some of the arcs. -/
def carrier (A : Finset E) : Set Sphere2 := (⋃ v, G.piece v) ∪ ⋃ e ∈ A, G.arc e '' Icc 0 1

/-- The pieces and arcs with one label. -/
def part (f : V → V) (A : Finset E) (q : V) : Set Sphere2 :=
  (⋃ v ∈ {v | f v = q}, G.piece v) ∪ ⋃ e ∈ {e | e ∈ A ∧ f (G.first e) = q}, G.arc e '' Icc 0 1

/-- The regions left by some of the arcs. -/
def regions (A : Finset E) : Set (Set Sphere2) :=
  connectedComponentIn (G.carrier A)ᶜ '' (G.carrier A)ᶜ

theorem piece_subset_carrier (A : Finset E) (v : V) : G.piece v ⊆ G.carrier A :=
  (subset_iUnion G.piece v).trans subset_union_left

theorem part_subset_carrier (f : V → V) (A : Finset E) (q : V) : G.part f A q ⊆ G.carrier A :=
  union_subset_union (iUnion₂_subset fun v _ => subset_iUnion G.piece v)
    (iUnion₂_subset fun e he => subset_iUnion₂ (s := fun e _ => G.arc e '' Icc 0 1) e he.1)

theorem exists_mem_part (f : V → V) {A : Finset E} {x : Sphere2} (hx : x ∈ G.carrier A) :
    ∃ v, x ∈ G.part f A (f v) := by
  rcases hx with hx | hx
  · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
    exact ⟨v, Or.inl (mem_biUnion (show v ∈ {w | f w = f v} from rfl) hv)⟩
  · obtain ⟨e, he, hv⟩ := mem_iUnion₂.1 hx
    exact ⟨G.first e, Or.inr (mem_biUnion (x := e) ⟨he, rfl⟩ hv)⟩

theorem carrier_insert [DecidableEq E] (A : Finset E) (e : E) :
    G.carrier (insert e A) = G.carrier A ∪ G.arc e '' Icc 0 1 := by
  simp only [carrier, Finset.set_biUnion_insert]
  rw [union_comm (G.arc e '' _), union_assoc]

section

variable [Finite V]

theorem isClosed_carrier (A : Finset E) : IsClosed (G.carrier A) :=
  (isClosed_iUnion_of_finite G.isClosed_piece).union (A.finite_toSet.isClosed_biUnion
    fun e _ => (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed)

theorem isClosed_part (f : V → V) (A : Finset E) (q : V) : IsClosed (G.part f A q) :=
  ((Set.toFinite _).isClosed_biUnion fun v _ => G.isClosed_piece v).union
    ((A.finite_toSet.subset fun _ h => h.1).isClosed_biUnion
      fun e _ => (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed)

theorem isChord {A : Finset E} {e : E} (he : e ∉ A) : IsChord (G.carrier A) (G.arc e) where
  isClosed := G.isClosed_carrier A
  continuousOn := G.continuousOn_arc e
  injOn := G.injOn_arc e
  left_mem := G.piece_subset_carrier A _ (G.arc_zero e)
  right_mem := G.piece_subset_carrier A _ (G.arc_one e)
  notMem t ht hm := by
    rcases hm with hm | hm
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hm
      exact G.arc_notMem e v t ht hv
    · obtain ⟨e', he', s, hs, hse⟩ := mem_iUnion₂.1 hm
      exact G.arc_ne e e' (fun h => he (h ▸ he')) t ht s hs hse.symm

omit [Finite V] in
/-- Parts with different labels are apart. -/
theorem disjoint_part {f : V → V} {A : Finset E} (hA : ∀ e ∈ A, f (G.first e) = f (G.last e))
    {p q : V} (hpq : p ≠ q) : Disjoint (G.part f A p) (G.part f A q) := by
  have h₁ : ∀ {e v}, e ∈ A → ∀ s ∈ Icc (0 : ℝ) 1, G.arc e s ∈ G.piece v → f v = f (G.first e) := by
    intro e v he s hs hv
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · rw [G.piece_disjoint.eq fun h => h.ne_of_mem hv (G.arc_zero e) rfl]
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · rw [hA e he, G.piece_disjoint.eq fun h => h.ne_of_mem hv (G.arc_one e) rfl]
    exact absurd hv (G.arc_notMem e v s ⟨h0, h1⟩)
  rw [Set.disjoint_left]
  rintro x (hx | hx) (hy | hy)
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hy
    obtain rfl := G.piece_disjoint.eq fun h => h.ne_of_mem hxv hxw rfl
    exact hpq (hv.symm.trans hw)
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
    obtain ⟨e, ⟨he, hq⟩, s, hs, rfl⟩ := mem_iUnion₂.1 hy
    exact hpq (hv.symm.trans ((h₁ he s hs hxv).trans hq))
  · obtain ⟨e, ⟨he, hp⟩, s, hs, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hy
    exact hpq (hp.symm.trans ((h₁ he s hs hxv).symm.trans hv))
  · obtain ⟨e, ⟨he, hp⟩, s, hs, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨e', ⟨he', hq⟩, s', hs', hss⟩ := mem_iUnion₂.1 hy
    refine hpq (hp.symm.trans (Eq.trans ?_ hq))
    by_cases hee : e = e'
    · rw [hee]
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · exact (h₁ he' s' hs' (hss ▸ G.arc_zero e))
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact (hA e he).trans (h₁ he' s' hs' (hss ▸ G.arc_one e))
    exact absurd hss.symm (G.arc_ne e e' hee s ⟨h0, h1⟩ s' hs')

end

variable [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The labels of the parts at a region. -/
def touched (f : V → V) (A : Finset E) (R : Set Sphere2) : Finset V :=
  (Finset.univ.image f).filter fun q => (closure R ∩ G.part f A q).Nonempty

theorem mem_touched {f : V → V} {A : Finset E} {R : Set Sphere2} {z : Sphere2}
    (hz : z ∈ closure R) {v : V} (hv : z ∈ G.part f A (f v)) : f v ∈ G.touched f A R := by
  classical
  simp only [touched, Finset.mem_filter]
  exact ⟨Finset.mem_image_of_mem f (Finset.mem_univ v), z, hz, hv⟩

variable [DecidableEq E]

/-- One more arc. -/
theorem exists_count_insert {A : Finset E} {e : E} (he : e ∉ A) {f : V → V}
    {S : Finset (Set Sphere2)} (hS : (S : Set (Set Sphere2)) = G.regions A)
    (hA : ∀ a ∈ A, f (G.first a) = f (G.last a)) (hpre : ∀ q, IsPreconnected (G.part f A q))
    (hcard : S.card + Fintype.card V = A.card + (Finset.univ.image f).card + 1)
    (hsum : ∑ R ∈ S, (((G.touched f A R).card : ℤ) - 1) ≤ (Finset.univ.image f).card - 1) :
    ∃ (f' : V → V) (S' : Finset (Set Sphere2)),
      (S' : Set (Set Sphere2)) = G.regions (insert e A) ∧
      (∀ a ∈ insert e A, f' (G.first a) = f' (G.last a)) ∧
      (∀ q, IsPreconnected (G.part f' (insert e A) q)) ∧
      S'.card + Fintype.card V = (insert e A).card + (Finset.univ.image f').card + 1 ∧
      ∑ R ∈ S', (((G.touched f' (insert e A) R).card : ℤ) - 1) ≤
        (Finset.univ.image f').card - 1 := by
  classical
  have h := G.isChord he
  set X := G.carrier A
  set c := G.arc e
  set L := c '' Icc 0 1
  set R := chordRegion X c
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨a, ha, b, hb, hab⟩ := exists_chord_sides h
  set Ua := connectedComponentIn (X ∪ L)ᶜ a
  set Ub := connectedComponentIn (X ∪ L)ᶜ b
  have hoff : ∀ {y}, y ∈ R \ L → y ∈ (X ∪ L)ᶜ := fun hy h' =>
    h'.elim (fun hX => connectedComponentIn_subset _ _ hy.1 hX) hy.2
  have hUR : ∀ {U}, U = Ua ∨ U = Ub → U ⊆ R \ L := by
    rintro U (rfl | rfl)
    exacts [hab ▸ subset_union_left, hab ▸ subset_union_right]
  have hUne : ∀ {U}, U = Ua ∨ U = Ub → U.Nonempty := by
    rintro U (rfl | rfl)
    exacts [⟨a, mem_connectedComponentIn (hoff ha)⟩, ⟨b, mem_connectedComponentIn (hoff hb)⟩]
  have hRS : R ∈ S := by
    rw [← Finset.mem_coe, hS]
    exact ⟨_, h.notMem _ hm, rfl⟩
  -- a region other than that of the chord stays as it is
  have hstay : ∀ x ∈ Xᶜ, connectedComponentIn Xᶜ x ≠ R →
      x ∈ (X ∪ L)ᶜ ∧ connectedComponentIn (X ∪ L)ᶜ x = connectedComponentIn Xᶜ x := by
    intro x hx hne
    have hmiss : connectedComponentIn Xᶜ x ⊆ (X ∪ L)ᶜ := fun y hy h' => by
      rcases h' with h' | ⟨s, hs, rfl⟩
      · exact connectedComponentIn_subset _ _ hy h'
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact connectedComponentIn_subset _ _ hy h.left_mem
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · exact connectedComponentIn_subset _ _ hy h.right_mem
      exact hne ((connectedComponentIn_eq hy).trans
        (connectedComponentIn_eq (h.apply_mem_chordRegion ⟨h0, h1⟩)).symm)
    exact ⟨hmiss (mem_connectedComponentIn hx), Subset.antisymm
      (connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left))
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hmiss)⟩
  have hdisj : ∀ T ∈ S.erase R, Disjoint T R := fun T hT => by
    obtain ⟨hne, hTS⟩ := Finset.mem_erase.1 hT
    rw [← Finset.mem_coe, hS] at hTS
    obtain ⟨x, -, rfl⟩ := hTS
    exact Set.disjoint_left.2 fun y hy hyR =>
      hne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyR).symm)
  -- the new labelling
  set p := f (G.first e) with hp
  set q := f (G.last e) with hq
  let g : V → V := fun y => if y = q then p else y
  have hgq : g q = p := if_pos rfl
  have hgp : g p = p := by by_cases h' : p = q <;> simp [g, h']
  refine ⟨g ∘ f, S.erase R ∪ {Ua, Ub}, ?_, fun x hx => ?_, fun r => ?_, ?_⟩
  · rw [regions, G.carrier_insert, Finset.coe_union, Finset.coe_erase, hS, regions,
      Finset.coe_insert, Finset.coe_singleton]
    refine Subset.antisymm ?_ ?_
    · rintro T (⟨⟨x, hx, rfl⟩, hne⟩ | hT)
      · obtain ⟨hx', hx''⟩ := hstay x hx hne
        exact ⟨x, hx', hx''⟩
      · rcases hT with rfl | hT
        exacts [⟨a, hoff ha, rfl⟩, ⟨b, hoff hb, hT.symm⟩]
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxR : connectedComponentIn Xᶜ x = R
      · refine Or.inr ?_
        have hxR' : x ∈ R \ L := ⟨hxR ▸ mem_connectedComponentIn (fun h' => hx (Or.inl h')),
          fun h' => hx (Or.inr h')⟩
        rw [hab] at hxR'
        exact hxR'.imp (fun h' => (connectedComponentIn_eq h').symm)
          (fun h' => (connectedComponentIn_eq h').symm)
      · exact Or.inl ⟨⟨x, fun h' => hx (Or.inl h'), (hstay x (fun h' =>
          hx (Or.inl h')) hxR).2.symm⟩,
          fun h' => hxR ((hstay x (fun h'' => hx (Or.inl h'')) hxR).2.symm.trans h')⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · show g p = g q
      rw [hgp, hgq]
    · exact congrArg g (hA x hx)
  · -- the parts stay connected
    have hsub : ∀ {y}, g y = r → G.part f A y ⊆ G.part (g ∘ f) (insert e A) r := fun hy =>
      union_subset_union
        (biUnion_subset_biUnion_left fun v (hv : f v = _) => show g (f v) = r by rw [hv, hy])
        (biUnion_subset_biUnion_left fun a' (ha' : a' ∈ A ∧ _) =>
          show a' ∈ insert e A ∧ g (f (G.first a')) = r from
            ⟨Finset.mem_insert_of_mem ha'.1, by rw [ha'.2, hy]⟩)
    by_cases hr : r = p
    · subst hr
      have hL : L ⊆ G.part (g ∘ f) (insert e A) p := fun z hz => Or.inr
        (mem_biUnion (x := e) ⟨Finset.mem_insert_self e A, hgp⟩ hz)
      have hP : G.part (g ∘ f) (insert e A) p = G.part f A p ∪ L ∪ G.part f A q := by
        refine Subset.antisymm ?_ (union_subset (union_subset (hsub hgp) hL) (hsub hgq))
        have key : ∀ y, g y = p → y = p ∨ y = q := fun y hy => by
          by_cases h' : y = q
          · exact Or.inr h'
          · exact Or.inl (by simpa [g, h'] using hy)
        rintro z (hz | hz)
        · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
          rcases key _ hv with h' | h'
          exacts [Or.inl (Or.inl (Or.inl (mem_biUnion (show v ∈ {w | f w = p} from h') hzv))),
            Or.inr (Or.inl (mem_biUnion (show v ∈ {w | f w = q} from h') hzv))]
        · obtain ⟨a', ⟨ha', ha''⟩, hza⟩ := mem_iUnion₂.1 hz
          rcases Finset.mem_insert.1 ha' with rfl | ha'
          · exact Or.inl (Or.inr hza)
          rcases key _ ha'' with h' | h'
          exacts [Or.inl (Or.inl (Or.inr (mem_biUnion (x := a') ⟨ha', h'⟩ hza))),
            Or.inr (Or.inr (mem_biUnion (x := a') ⟨ha', h'⟩ hza))]
      rw [hP]
      have h0 : c 0 ∈ G.part f A p :=
        Or.inl (mem_biUnion (show G.first e ∈ {w | f w = p} from rfl) (G.arc_zero e))
      have h1 : c 1 ∈ G.part f A q :=
        Or.inl (mem_biUnion (show G.last e ∈ {w | f w = q} from rfl) (G.arc_one e))
      have hLpre : IsPreconnected L := isPreconnected_Icc.image c h.continuousOn
      exact ((hpre p).union _ h0 (mem_image_of_mem c (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
        hLpre).union _ (Or.inr (mem_image_of_mem c (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1))) h1
        (hpre q)
    · have hrq : ∀ y, g y = r ↔ y ≠ q ∧ y = r := fun y => by
        by_cases h' : y = q <;> simp [g, h', Ne.symm hr]
      by_cases hrq' : r = q
      · convert isPreconnected_empty
        refine Set.eq_empty_of_forall_notMem ?_
        rintro z (hz | hz)
        · obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 hz
          obtain ⟨h1, h2⟩ := (hrq _).1 hv
          exact h1 (h2.trans hrq')
        · obtain ⟨a', ⟨-, ha''⟩, -⟩ := mem_iUnion₂.1 hz
          obtain ⟨h1, h2⟩ := (hrq _).1 ha''
          exact h1 (h2.trans hrq')
      · have hP : G.part (g ∘ f) (insert e A) r = G.part f A r := by
          refine Subset.antisymm ?_ (hsub ((hrq r).2 ⟨hrq', rfl⟩))
          rintro z (hz | hz)
          · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
            exact Or.inl (mem_biUnion (show v ∈ {w | f w = r} from ((hrq _).1 hv).2) hzv)
          · obtain ⟨a', ⟨ha', ha''⟩, hza⟩ := mem_iUnion₂.1 hz
            rcases Finset.mem_insert.1 ha' with rfl | ha'
            · exact absurd (hgp.symm.trans ha'').symm hr
            exact Or.inr (mem_biUnion (x := a') ⟨ha', ((hrq _).1 ha'').2⟩ hza)
        rw [hP]
        exact hpre r
  · -- the count
    set C := Finset.univ.image f
    have hC : Finset.univ.image (g ∘ f) = C.image g := Finset.image_image.symm
    have hpC : p ∈ C := Finset.mem_image_of_mem f (Finset.mem_univ _)
    have hqC : q ∈ C := Finset.mem_image_of_mem f (Finset.mem_univ _)
    have hnotin : ∀ U, U = Ua ∨ U = Ub → U ∉ S.erase R := fun U hU hUS => by
      obtain ⟨x, hx⟩ := hUne hU
      exact Set.disjoint_left.1 (hdisj U hUS) hx (hUR hU hx).1
    have hpt : p ∈ G.touched f A R ∧ q ∈ G.touched f A R := by
      have hcl : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ closure R := fun s hs => by
        have hw : ContinuousWithinAt c (Ioo 0 1) s :=
          (h.continuousOn s hs).mono Ioo_subset_Icc_self
        exact closure_mono (s := c '' Ioo 0 1) (fun _ ⟨z, hz, e⟩ => e ▸ h.apply_mem_chordRegion hz)
          (hw.mem_closure_image (by rwa [closure_Ioo zero_ne_one]))
      exact ⟨G.mem_touched (hcl 0 (by simp)) (v := G.first e)
          (Or.inl (mem_biUnion (show G.first e ∈ {w | f w = p} from rfl) (G.arc_zero e))),
        G.mem_touched (hcl 1 (by simp)) (v := G.last e)
          (Or.inl (mem_biUnion (show G.last e ∈ {w | f w = q} from rfl) (G.arc_one e)))⟩
    have htouch : ∀ T, (T ∈ S.erase R → G.touched (g ∘ f) (insert e A) T ⊆
        (G.touched f A T).image g) ∧ ((T = Ua ∨ T = Ub) → G.touched (g ∘ f) (insert e A) T ⊆
          (G.touched f A R).image g) := by
      intro T
      have key : ∀ z, ∀ r, z ∈ G.part (g ∘ f) (insert e A) r → z ∈ X ∨ (z ∈ L ∧ r = p) → ∀ W,
          z ∈ closure W → (z ∈ X ∨ W = R) → r ∈ (G.touched f A W).image g := by
        intro z r hz hz' W hzW hXW
        by_cases hzX : z ∈ X
        · obtain ⟨v, hv⟩ := G.exists_mem_part f hzX
          refine Finset.mem_image.2 ⟨f v, G.mem_touched hzW hv, ?_⟩
          by_contra hne
          refine (G.disjoint_part (f := g ∘ f) (A := insert e A) (fun x hx => ?_) hne).ne_of_mem
            ?_ hz rfl
          · rcases Finset.mem_insert.1 hx with rfl | hx
            · show g p = g q; rw [hgp, hgq]
            · exact congrArg g (hA x hx)
          rcases hv with hv | hv
          · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hv
            exact Or.inl (mem_biUnion (x := w) (show g (f w) = g (f v) by rw [hw]) hzw)
          · obtain ⟨a', ⟨ha', ha''⟩, hza⟩ := mem_iUnion₂.1 hv
            exact Or.inr (mem_biUnion (x := a') ⟨Finset.mem_insert_of_mem ha',
              show g (f (G.first a')) = g (f v) by rw [ha'']⟩ hza)
        · obtain rfl := (hz'.resolve_left hzX).2
          exact Finset.mem_image.2 ⟨p, (hXW.resolve_left hzX) ▸ hpt.1, hgp⟩
      have hcover : ∀ z r, z ∈ G.part (g ∘ f) (insert e A) r → z ∈ X ∨ (z ∈ L ∧ r = p) := by
        intro z r hz
        by_cases hzX : z ∈ X
        · exact Or.inl hzX
        have hzL : z ∈ L :=
          ((G.carrier_insert A e).le (G.part_subset_carrier _ _ _ hz)).resolve_left hzX
        refine Or.inr ⟨hzL, ?_⟩
        rcases hz with hz | hz
        · obtain ⟨v, -, hzv⟩ := mem_iUnion₂.1 hz
          exact absurd (G.piece_subset_carrier A v hzv) hzX
        · obtain ⟨a', ⟨ha', ha''⟩, hza⟩ := mem_iUnion₂.1 hz
          rcases Finset.mem_insert.1 ha' with rfl | ha'
          · exact ha''.symm.trans hgp
          · exact absurd (Or.inr (mem_biUnion (x := a') ha' hza)) hzX
      refine ⟨fun hT r hr => ?_, fun hT r hr => ?_⟩
      · simp only [touched, Finset.mem_filter] at hr
        obtain ⟨-, z, hzT, hz⟩ := hr
        refine key z r hz (hcover z r hz) T hzT (Or.inl ?_)
        rcases hcover z r hz with h' | ⟨⟨s, hs, rfl⟩, -⟩
        · exact h'
        rcases eq_or_lt_of_le hs.1 with rfl | h0
        · exact h.left_mem
        rcases eq_or_lt_of_le hs.2 with rfl | h1
        · exact h.right_mem
        obtain ⟨w, hwR, hwT⟩ := mem_closure_iff.1 hzT R h.isClosed.isOpen_compl.connectedComponentIn
          (h.apply_mem_chordRegion ⟨h0, h1⟩)
        exact absurd hwR (Set.disjoint_left.1 (hdisj T hT) hwT)
      · simp only [touched, Finset.mem_filter] at hr
        obtain ⟨-, z, hzT, hz⟩ := hr
        exact key z r hz (hcover z r hz) R (closure_mono ((hUR hT).trans sdiff_subset) hzT)
          (Or.inr rfl)
    have hrest : ∑ T ∈ S.erase R, (((G.touched (g ∘ f) (insert e A) T).card : ℤ) - 1) ≤
        ∑ T ∈ S.erase R, (((G.touched f A T).card : ℤ) - 1) :=
      Finset.sum_le_sum fun T hT => by
        have := (Finset.card_le_card ((htouch T).1 hT)).trans Finset.card_image_le
        omega
    rw [← Finset.add_sum_erase S _ hRS] at hsum
    rw [hC, Finset.card_insert_of_notMem he]
    have hSc := Finset.card_erase_add_one hRS
    by_cases hpq : p = q
    · -- the ends are joined: the region splits
      have hgid : C.image g = C := by
        refine (Finset.image_congr fun y _ => ?_).trans Finset.image_id
        by_cases h' : y = q <;> simp [g, h', hpq]
      have h0 : c 0 ∈ G.part f A p :=
        Or.inl (mem_biUnion (show G.first e ∈ {w | f w = p} from rfl) (G.arc_zero e))
      have h1 : c 1 ∈ G.part f A p :=
        Or.inl (mem_biUnion (show G.last e ∈ {w | f w = p} from hpq.symm) (G.arc_one e))
      have hne := h.sides_ne (G.isClosed_part f A p) (hpre p) (G.part_subset_carrier f A p)
        h0 h1 ha hab
      have hU : Ua ≠ Ub := fun h' => hne (connectedComponentIn_eq
        (connectedComponentIn_mono a (compl_subset_compl.2
          (union_subset_union_left _ (G.part_subset_carrier f A p)))
          (show b ∈ Ua from h' ▸ mem_connectedComponentIn (hoff hb))))
      have hgi : ∀ s : Finset V, s.image g = s := fun s =>
        (Finset.image_congr fun y _ => by by_cases h' : y = q <;> simp [g, h', hpq]).trans
          Finset.image_id
      have hunion : Disjoint (S.erase R) {Ua, Ub} := Finset.disjoint_right.2 fun U hU' =>
        hnotin U (by simpa using hU')
      rw [Finset.card_union_of_disjoint hunion, Finset.card_pair hU, hgid,
        Finset.sum_union hunion, Finset.sum_pair hU]
      refine ⟨by omega, ?_⟩
      have ta := (htouch Ua).2 (Or.inl rfl)
      have tb := (htouch Ub).2 (Or.inr rfl)
      rw [hgi] at ta tb
      set Ta := G.touched (g ∘ f) (insert e A) Ua
      set Tb := G.touched (g ∘ f) (insert e A) Ub
      have hinter : Ta ∩ Tb ⊆ {p} := by
        intro r hr
        rw [Finset.mem_singleton]
        by_contra hrp
        simp only [Ta, Tb, Finset.mem_inter, touched, Finset.mem_filter] at hr
        obtain ⟨⟨-, z, hza, hz⟩, -, w, hwb, hw⟩ := hr
        have hrp' : ∀ {y}, g y = r → y = r := fun {y} hy => by
          by_cases h' : y = q
          · exact absurd (hgq.symm.trans (h' ▸ hy)).symm hrp
          · simpa [g, h'] using hy
        -- the part with that label is off the chord and the part of its ends
        have hP : G.part (g ∘ f) (insert e A) r ⊆ G.part f A r := by
          rintro z (hz | hz)
          · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
            exact Or.inl (mem_biUnion (show v ∈ {w | f w = r} from hrp' hv) hzv)
          · obtain ⟨a', ⟨ha', ha''⟩, hza⟩ := mem_iUnion₂.1 hz
            rcases Finset.mem_insert.1 ha' with rfl | ha'
            · exact absurd (hgp.symm.trans ha'').symm hrp
            exact Or.inr (mem_biUnion (x := a') ⟨ha', hrp' ha''⟩ hza)
        have hsub : G.part f A r ⊆ (G.part f A p ∪ L)ᶜ := by
          rintro y hy (hy' | ⟨s, hs, rfl⟩)
          · exact (G.disjoint_part hA hrp).ne_of_mem hy hy' rfl
          rcases eq_or_lt_of_le hs.1 with rfl | h0'
          · exact (G.disjoint_part hA hrp).ne_of_mem hy h0 rfl
          rcases eq_or_lt_of_le hs.2 with rfl | h1'
          · exact (G.disjoint_part hA hrp).ne_of_mem hy h1 rfl
          exact h.notMem s ⟨h0', h1'⟩ (G.part_subset_carrier f A r hy)
        have hmem : ∀ {y} (d : Sphere2), y ∈ closure (connectedComponentIn (X ∪ L)ᶜ d) →
            y ∈ G.part f A r → G.part f A r ⊆ connectedComponentIn (G.part f A p ∪ L)ᶜ d := by
          intro y d hy hy'
          have hy'' := closure_connectedComponentIn_inter_subset_of_isOpen
            ((G.isClosed_part f A p).union h.isClosed_image).isOpen_compl d
            ⟨closure_mono (connectedComponentIn_mono d (compl_subset_compl.2
              (union_subset_union_left _ (G.part_subset_carrier f A p)))) hy, hsub hy'⟩
          rw [connectedComponentIn_eq hy'']
          exact (hpre r).subset_connectedComponentIn hy' hsub
        refine hne ((connectedComponentIn_eq (hmem a hza (hP hz) (hP hz))).trans
          (connectedComponentIn_eq (hmem b hwb (hP hw) (hP hz))).symm)
      have := Finset.card_union_add_card_inter Ta Tb
      have := Finset.card_le_card (Finset.union_subset ta tb)
      have := (Finset.card_le_card hinter).trans (Finset.card_singleton p).le
      omega
    · -- the ends are in different parts: the region stays whole
      have hgimg : ∀ s : Finset V, p ∈ s → q ∈ s → s.image g = s.erase q := fun s hps hqs => by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases h' : x = q
          · simp [g, h', hps, hpq]
          · simp [g, h', hx]
        · rintro ⟨hy, hys⟩
          exact ⟨y, hys, by simp [g, hy]⟩
      have hsplit : X = G.part f A p ∪ ⋃ r ∈ {r | r ≠ p}, G.part f A r := by
        refine Subset.antisymm (fun z hz => ?_) (union_subset (G.part_subset_carrier f A p)
          (iUnion₂_subset fun r _ => G.part_subset_carrier f A r))
        obtain ⟨v, hv⟩ := G.exists_mem_part f hz
        by_cases h' : f v = p
        · exact Or.inl (h' ▸ hv)
        · exact Or.inr (mem_biUnion (show f v ∈ {r | r ≠ p} from h') hv)
      have hU : Ua = Ub := connectedComponentIn_eq <| h.joined_of_separated (G.isClosed_part f A p)
        ((Set.toFinite _).isClosed_biUnion fun r _ => G.isClosed_part f A r)
        (Set.disjoint_iUnion₂_right.2 fun r hr => G.disjoint_part hA (Ne.symm hr)) hsplit
        (Or.inl (mem_biUnion (show G.first e ∈ {w | f w = p} from rfl) (G.arc_zero e)))
        (mem_biUnion (show q ∈ {r | r ≠ p} from Ne.symm hpq)
          (Or.inl (mem_biUnion (show G.last e ∈ {w | f w = q} from rfl) (G.arc_one e))))
        (show b ∈ connectedComponentIn Xᶜ a by rw [← connectedComponentIn_eq ha.1]; exact hb.1)
        hb.2 ha.2
      rw [← hU, Finset.pair_eq_singleton]
      have hunion : Disjoint (S.erase R) {Ua} := Finset.disjoint_singleton_right.2
        (hnotin Ua (Or.inl rfl))
      rw [Finset.card_union_of_disjoint hunion, Finset.card_singleton, hgimg C hpC hqC,
        Finset.sum_union hunion, Finset.sum_singleton]
      have hc1 := Finset.card_erase_add_one hqC
      refine ⟨by omega, ?_⟩
      have ta := Finset.card_le_card ((htouch Ua).2 (Or.inl rfl))
      rw [hgimg _ hpt.1 hpt.2] at ta
      have hc2 := Finset.card_erase_add_one hpt.2
      omega

/-- **The count**: with all arcs put in, the regions, the joined parts, the pieces and the arcs
obey Euler's formula, and few regions are at several parts. -/
theorem exists_count (A : Finset E) :
    ∃ (f : V → V) (S : Finset (Set Sphere2)), (S : Set (Set Sphere2)) = G.regions A ∧
      (∀ a ∈ A, f (G.first a) = f (G.last a)) ∧ (∀ q, IsPreconnected (G.part f A q)) ∧
      S.card + Fintype.card V = A.card + (Finset.univ.image f).card + 1 ∧
      ∑ R ∈ S, (((G.touched f A R).card : ℤ) - 1) ≤ (Finset.univ.image f).card - 1 := by
  classical
  induction A using Finset.induction with
  | empty =>
    obtain ⟨x, hx⟩ := G.compl_nonempty
    have hcar : G.carrier ∅ = ⋃ v, G.piece v := by simp [carrier]
    have hR : connectedComponentIn (⋃ v, G.piece v)ᶜ x = (⋃ v, G.piece v)ᶜ :=
      (connectedComponentIn_subset _ _).antisymm
        (G.isPreconnected_compl.subset_connectedComponentIn hx subset_rfl)
    refine ⟨id, {(⋃ v, G.piece v)ᶜ}, ?_, fun a ha => absurd ha (Finset.notMem_empty a),
      fun q => ?_, ?_, ?_⟩
    · simp only [regions, hcar, Finset.coe_singleton]
      refine Subset.antisymm (fun T hT => ⟨x, hx, hR.trans hT.symm⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (connectedComponentIn_subset _ _).antisymm
        (G.isPreconnected_compl.subset_connectedComponentIn hy subset_rfl)
    · convert G.isPreconnected_piece q using 1
      simp [part]
    · simp only [Finset.card_singleton, Finset.image_id, Finset.card_univ, Finset.card_empty]
      omega
    · simp only [Finset.sum_singleton, Finset.image_id, Finset.card_univ]
      have : ((G.touched id ∅ (⋃ v, G.piece v)ᶜ).card : ℤ) ≤ Fintype.card V :=
        mod_cast Finset.card_le_univ _
      omega
  | insert e A he ih =>
    obtain ⟨f, S, hS, hA, hpre, hcard, hsum⟩ := ih
    obtain ⟨f', S', h'⟩ := G.exists_count_insert he hS hA hpre hcard hsum
    exact ⟨f', S', h'⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- A region with one connected part round it has connected complement and connected frontier. -/
theorem isPreconnected_frontier_of_subset [Finite V] {f : V → V} {A : Finset E} {q : V}
    (hq : IsPreconnected (G.part f A q)) {x : Sphere2}
    (hone : closure (connectedComponentIn (G.carrier A)ᶜ x) ∩ G.carrier A ⊆ G.part f A q) :
    IsPreconnected (connectedComponentIn (G.carrier A)ᶜ x)ᶜ ∧
      IsPreconnected (frontier (connectedComponentIn (G.carrier A)ᶜ x)) := by
  set R := connectedComponentIn (G.carrier A)ᶜ x with hR
  have hRo : IsOpen R := (G.isClosed_carrier A).isOpen_compl.connectedComponentIn
  have hfr : closure R \ R ⊆ G.part f A q := fun z hz => hone ⟨hz.1, by_contra fun h' =>
    hz.2 (closure_connectedComponentIn_inter_subset_of_isOpen
      (G.isClosed_carrier A).isOpen_compl x ⟨hz.1, h'⟩)⟩
  have hc : IsPreconnected Rᶜ := by
    rcases R.eq_empty_or_nonempty with he | hne
    · rw [he, compl_empty]; exact isPreconnected_univ
    rcases (Rᶜ).eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
    · rw [he]; exact isPreconnected_empty
    have key : ∀ y ∈ Rᶜ, (connectedComponentIn Rᶜ y ∩ G.part f A q).Nonempty := fun y hy => by
      obtain ⟨z, ⟨hzC, hzR⟩ | ⟨hzC, hzR⟩⟩ :=
        exists_mem_closure_connectedComponentIn_compl hne hy
      · exact absurd hzR
          ((hRo.isClosed_compl.closure_subset_iff.2 (connectedComponentIn_subset _ _)) hzC)
      · exact ⟨z, hzC, hfr ⟨hzR, connectedComponentIn_subset _ _ hzC⟩⟩
    have hsub : G.part f A q ⊆ Rᶜ := fun z hz hzR =>
      connectedComponentIn_subset _ _ hzR (G.part_subset_carrier f A q hz)
    refine isPreconnected_of_forall_pair fun y hy y' hy' => ?_
    obtain ⟨z, hz, hzP⟩ := key y hy
    obtain ⟨z', hz', hzP'⟩ := key y' hy'
    refine ⟨connectedComponentIn Rᶜ y, connectedComponentIn_subset _ _, mem_connectedComponentIn hy,
      ?_, isPreconnected_connectedComponentIn⟩
    rw [connectedComponentIn_eq hz, connectedComponentIn_eq
      (hq.subset_connectedComponentIn hzP hsub hzP'), ← connectedComponentIn_eq hz']
    exact mem_connectedComponentIn hy'
  exact ⟨hc, isPreconnected_frontier hRo isPreconnected_connectedComponentIn hc⟩

end ArcSystem

end Canon.Sphere2

end
