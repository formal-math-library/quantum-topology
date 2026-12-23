import Canon.Published3.Surface.Pseudosurface
import Mathlib.Algebra.CharP.Two
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for two-dimensional pseudomanifolds

* For a simplicial complex of dimension two the definition gives the usual one: the complex is pure
  and strongly connected, and no edge lies in more than two triangles.
* The surface of the tetrahedron, which has no boundary, and a single triangle, whose sides are its
  boundary, are pseudosurfaces; two triangles with only a vertex in common, or three triangles with
  a common edge, are not.
* The coboundary of a coboundary vanishes, and the functions on the vertices with coboundary zero
  are the constant ones.
-/

namespace Published3.Pseudosurface

open Finset Relation

variable {V E F : Type*} {ends : E → Finset V} {sides : F → Finset E}

/-- The value of a coboundary. -/
theorem coboundaryModTwo_apply (c : E → ZMod 2) (f : F) :
    coboundaryModTwo sides c f = ∑ e ∈ sides f, c e := by
  simp [coboundaryModTwo]

/-- The coboundary of a coboundary vanishes. -/
theorem coboundary_coboundary (h : IsPseudosurfaceWithBoundary ends sides) (c : V → ZMod 2) :
    coboundaryModTwo sides (coboundaryModTwo ends c) = 0 := by
  classical
  funext f
  simp only [coboundaryModTwo_apply]
  have h1 : ∀ e ∈ sides f, ∑ v ∈ ends e, c v =
      ∑ v ∈ (sides f).biUnion ends, if v ∈ ends e then c v else 0 := fun e he => by
    rw [sum_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem ends he)]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_eq_zero fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h2 := h.even_card f v
  have h3 : ((#{e ∈ sides f | v ∈ ends e} : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    convert h2.two_dvd
  rw [h3, zero_mul]

/-- The functions on the vertices with coboundary zero are the constant ones. -/
theorem coboundary_eq_zero_iff (h : IsPseudosurfaceWithBoundary ends sides) (c : V → ZMod 2) :
    coboundaryModTwo ends c = 0 ↔ ∀ v w, c v = c w := by
  classical
  have key : ∀ e, ∃ v w, v ≠ w ∧ ends e = {v, w} := fun e => card_eq_two.1 (h.card_ends e)
  constructor
  · intro h0 v w
    induction h.vertices_joined v w with
    | refl => rfl
    | tail _ hw ih =>
      obtain ⟨e, h1, h2⟩ := hw
      rw [ih]
      obtain ⟨a, b, hab, he⟩ := key e
      have h3 := congrFun h0 e
      rw [coboundaryModTwo_apply, he, sum_pair hab] at h3
      have h4 : c a = c b := CharTwo.add_eq_zero.1 h3
      rw [he] at h1 h2
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [h4]
  · intro hc
    funext e
    obtain ⟨a, b, hab, he⟩ := key e
    rw [coboundaryModTwo_apply, he, sum_pair hab, hc a b]
    exact CharTwo.add_self_eq_zero _

/-- Every vertex is the end of an edge. -/
theorem exists_mem_ends (h : IsPseudosurfaceWithBoundary ends sides) (v : V) : ∃ e, v ∈ ends e := by
  obtain ⟨f⟩ := h.nonempty
  obtain ⟨e, -⟩ := h.sides_nonempty f
  obtain ⟨w, -, hwv⟩ := exists_mem_ne (by rw [h.card_ends e]; norm_num) v
  obtain h0 | ⟨_, ⟨e, he, -⟩, -⟩ := (h.vertices_joined v w).cases_head
  · exact absurd h0.symm hwv
  · exact ⟨e, he⟩

/-- The sides of the triangles of a finite simplicial complex. -/
noncomputable def triangleSides [Fintype V] (K : AbstractSimplicialComplex V)
    (f : {s // s ∈ K ∧ s.card = 3}) : Finset {s // s ∈ K ∧ s.card = 2} :=
  (Set.toFinite {e : {s // s ∈ K ∧ s.card = 2} | e.1 ⊆ f.1}).toFinset

/-- For a finite simplicial complex the definition gives the usual one: there is a triangle, every
vertex and every edge lies in a triangle, no edge lies in more than two, and any two triangles are
joined by a chain of triangles in which neighbours have an edge in common. -/
theorem simplicial_iff [Fintype V] (K : AbstractSimplicialComplex V) :
    IsPseudosurfaceWithBoundary (fun e : {s // s ∈ K ∧ s.card = 2} => e.1) (triangleSides K) ↔
    (∃ f ∈ K, f.card = 3) ∧ (∀ s ∈ K, s.card ≤ 2 → ∃ f ∈ K, f.card = 3 ∧ s ⊆ f) ∧
      (∀ e ∈ K, e.card = 2 → {f | f ∈ K ∧ f.card = 3 ∧ e ⊆ f}.encard ≤ 2) ∧
      ∀ f g : {s // s ∈ K ∧ s.card = 3},
        ReflTransGen (fun f g => ∃ e : Finset V, e.card = 2 ∧ e ⊆ f.1 ∧ e ⊆ g.1) f g := by
  classical
  have hmem : ∀ e f, e ∈ triangleSides K f ↔ e.1 ⊆ f.1 := fun e f => by simp [triangleSides]
  have hsub : ∀ f ∈ K, ∀ s ⊆ f, s.Nonempty → s ∈ K := fun f hf s hs h0 =>
    (K.isRelLowerSet_faces hf).2 hs h0
  have hcard : ∀ e : {s // s ∈ K ∧ s.card = 2}, {f | e ∈ triangleSides K f}.encard =
      {f | f ∈ K ∧ f.card = 3 ∧ e.1 ⊆ f}.encard := fun e => by
    rw [← Subtype.val_injective.encard_image]
    congr 1
    ext f
    simp only [hmem, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨g, h, hg⟩ => hg ▸ ⟨g.2.1, g.2.2, h⟩, fun h => ⟨⟨f, h.1, h.2.1⟩, h.2.2, rfl⟩⟩
  constructor
  · intro h
    obtain ⟨f⟩ := h.nonempty
    refine ⟨⟨f.1, f.2⟩, fun s hs h2 => ?_, fun e he h2 => hcard ⟨e, he, h2⟩ ▸ h.encard_le _,
      fun f g => ReflTransGen.mono (fun f g ⟨e, h1, h2⟩ =>
        ⟨e.1, e.2.2, (hmem _ _).1 h1, (hmem _ _).1 h2⟩) _ _ (h.faces_joined f g)⟩
    obtain ⟨e, he⟩ : ∃ e : {s // s ∈ K ∧ s.card = 2}, s ⊆ e.1 := by
      have h0 : 0 < s.card := card_pos.2 (K.isRelLowerSet_faces hs).1
      obtain h1 | h1 : s.card = 1 ∨ s.card = 2 := by omega
      · obtain ⟨v, rfl⟩ := card_eq_one.1 h1
        exact (exists_mem_ends h v).imp fun e he => singleton_subset_iff.2 he
      · exact ⟨⟨s, hs, h1⟩, subset_rfl⟩
    obtain ⟨f, hf⟩ := h.exists_mem_sides e
    exact ⟨f.1, f.2.1, f.2.2, he.trans ((hmem _ _).1 hf)⟩
  · rintro ⟨⟨f, hf, h3⟩, hpure, hle, hjoin⟩
    have hvertex : ∀ v, ∃ f : {s // s ∈ K ∧ s.card = 3}, v ∈ f.1 := fun v =>
      have ⟨f, hf, h3, hv⟩ := hpure {v} (K.singleton_mem v) (by simp)
      ⟨⟨f, hf, h3⟩, singleton_subset_iff.1 hv⟩
    have hedge : ∀ f : {s // s ∈ K ∧ s.card = 3}, ∀ v ∈ f.1, ∀ w ∈ f.1, v ≠ w →
        ∃ e : {s // s ∈ K ∧ s.card = 2}, v ∈ e.1 ∧ w ∈ e.1 := fun f v hv w hw hvw =>
      ⟨⟨{v, w}, hsub f.1 f.2.1 _ (by simp [insert_subset_iff, hv, hw]) (by simp), card_pair hvw⟩,
        by simp, by simp⟩
    refine ⟨⟨⟨f, hf, h3⟩⟩, fun f => ?_, fun e => ?_, fun e => e.2.2, fun f v => ?_,
      fun e => hcard e ▸ hle e.1 e.2.1 e.2.2, fun v w => ?_, fun f g =>
        ReflTransGen.mono (fun f g ⟨e, h2, h1, h1'⟩ => ⟨⟨e, hsub f.1 f.2.1 e h1
          (card_pos.1 (by omega)), h2⟩, (hmem _ _).2 h1, (hmem _ _).2 h1'⟩) _ _ (hjoin f g)⟩
    · obtain ⟨e, he, h2⟩ := exists_subset_card_eq (by omega : 2 ≤ f.1.card)
      exact ⟨⟨e, hsub f.1 f.2.1 e he (card_pos.1 (by omega)), h2⟩, (hmem _ _).2 he⟩
    · obtain ⟨f, hf, h3, he⟩ := hpure e.1 e.2.1 e.2.2.le
      exact ⟨⟨f, hf, h3⟩, (hmem _ _).2 he⟩
    · by_cases hv : v ∈ f.1
      · have hpair : ∀ w ∈ f.1.erase v, {v, w} ∈ K ∧ #{v, w} = 2 := fun w hw =>
          ⟨hsub f.1 f.2.1 _ (by simp [insert_subset_iff, hv, mem_of_mem_erase hw]) (by simp),
            card_pair (ne_of_mem_erase hw).symm⟩
        have h2 : #(f.1.erase v) = #{e ∈ triangleSides K f | v ∈ e.1} := by
          refine card_bij (fun w hw => ⟨{v, w}, hpair w hw⟩) (fun w hw => ?_)
            (fun a ha b hb e => ?_) fun e he => ?_
          · simp [hmem, insert_subset_iff, hv, mem_of_mem_erase hw]
          · have h4 : ({v, a} : Finset V) = {v, b} := congrArg Subtype.val e
            have h5 : a ∈ ({v, b} : Finset V) := h4 ▸ by simp
            simpa [ne_of_mem_erase ha] using h5
          · rw [mem_filter, hmem] at he
            obtain ⟨w, hw⟩ := card_eq_one.1 (show #(e.1.erase v) = 1 by
              rw [card_erase_of_mem he.2, e.2.2])
            have hw' : w ∈ e.1.erase v := hw ▸ mem_singleton_self w
            have h4 : {v, w} = e.1 := (congrArg (insert v) hw).symm.trans (insert_erase he.2)
            exact ⟨w, mem_erase.2 ⟨ne_of_mem_erase hw', he.1 (mem_of_mem_erase hw')⟩,
              Subtype.ext h4⟩
        rw [← h2, card_erase_of_mem hv, f.2.2]
        decide
      · rw [filter_false_of_mem fun e he h => hv ((hmem _ _).1 he h)]
        simp
    · obtain ⟨f, hv⟩ := hvertex v
      obtain ⟨g, hw⟩ := hvertex w
      have key : ∀ g, ReflTransGen (fun f g : {s // s ∈ K ∧ s.card = 3} =>
          ∃ e : Finset V, e.card = 2 ∧ e ⊆ f.1 ∧ e ⊆ g.1) f g → ∀ w ∈ g.1,
          ReflTransGen (fun v w => ∃ e : {s // s ∈ K ∧ s.card = 2}, v ∈ e.1 ∧ w ∈ e.1) v w := by
        have hone : ∀ g : {s // s ∈ K ∧ s.card = 3}, ∀ v ∈ g.1, ∀ w ∈ g.1, ReflTransGen
            (fun v w => ∃ e : {s // s ∈ K ∧ s.card = 2}, v ∈ e.1 ∧ w ∈ e.1) v w := by
          intro g v hv w hw
          rcases eq_or_ne v w with rfl | hvw
          · exact .refl
          · exact .single (hedge g v hv w hw hvw)
        intro g hg
        induction hg with
        | refl => exact hone f v hv
        | tail _ hstep ih =>
          intro w hw
          obtain ⟨e, h2, h4, h5⟩ := hstep
          obtain ⟨u, hu⟩ := card_pos.1 (show 0 < e.card by omega)
          exact (ih u (h4 hu)).trans (hone _ u (h5 hu) w hw)
      exact key g (hjoin f g) w hw

/-- The surface of the tetrahedron is a pseudosurface. -/
theorem isPseudosurface_tetrahedron :
    IsPseudosurfaceWithBoundary (fun e : {s : Finset (Fin 4) // s.card = 2} => e.1)
      fun f : {s : Finset (Fin 4) // s.card = 3} => {e | e.1 ⊆ f.1} := by
  have h1 : ∀ (f : {s : Finset (Fin 4) // s.card = 3}) (v : Fin 4),
      Even #{e : {s : Finset (Fin 4) // s.card = 2} | e.1 ⊆ f.1 ∧ v ∈ e.1} := by decide
  have h2 : ∀ e : {s : Finset (Fin 4) // s.card = 2},
      #{f : {s : Finset (Fin 4) // s.card = 3} | e.1 ⊆ f.1} ≤ 2 := by decide
  have h3 : ∀ f g : {s : Finset (Fin 4) // s.card = 3}, ∃ e : {s : Finset (Fin 4) // s.card = 2},
      e.1 ⊆ f.1 ∧ e.1 ⊆ g.1 := by decide
  refine ⟨⟨⟨{0, 1, 2}, rfl⟩⟩, by decide, by decide, fun e => e.2, fun f v => ?_, fun e => ?_,
    fun v w => ?_, fun f g => .single ?_⟩
  · rw [filter_filter]
    convert h1 f v
  · refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (h2 e))
    rw [← Set.encard_coe_eq_coe_finsetCard]
    simp
  · rcases eq_or_ne v w with rfl | h
    · exact .refl
    · exact .single ⟨⟨{v, w}, card_pair h⟩, by simp, by simp⟩
  · simpa using h3 f g

/-- A single triangle is a pseudosurface with boundary. -/
theorem isPseudosurface_triangle :
    IsPseudosurfaceWithBoundary (![{0, 1}, {0, 2}, {1, 2}] : Fin 3 → Finset (Fin 3))
      fun _ : Unit => univ := by
  have h1 : ∀ v : Fin 3, Even #{e : Fin 3 | v ∈ (![{0, 1}, {0, 2}, {1, 2}] :
      Fin 3 → Finset (Fin 3)) e} := by decide
  have h2 : ∀ v w : Fin 3, ∃ e : Fin 3, v ∈ (![{0, 1}, {0, 2}, {1, 2}] : Fin 3 → Finset (Fin 3)) e ∧
      w ∈ (![{0, 1}, {0, 2}, {1, 2}] : Fin 3 → Finset (Fin 3)) e := by decide
  exact ⟨inferInstance, by decide, by decide, by decide, fun _ v => by convert h1 v,
    fun e => (Set.encard_le_one_iff.2 fun _ _ _ _ => rfl).trans one_le_two,
    fun v w => .single (h2 v w), fun _ _ => .refl⟩

/-- The empty complex is not a pseudosurface. -/
theorem not_empty : ¬ IsPseudosurfaceWithBoundary (fun _ : Empty => (∅ : Finset Empty))
    fun _ : Empty => (∅ : Finset Empty) := fun h => not_isEmpty_of_nonempty Empty (h := h.nonempty)
      inferInstance

/-- A face without sides is not allowed. -/
theorem not_sideless : ¬ IsPseudosurfaceWithBoundary (fun _ : Empty => (∅ : Finset Unit))
    fun _ : Unit => (∅ : Finset Empty) := fun h => (h.sides_nonempty ()).ne_empty rfl

/-- Two triangles with only a vertex in common do not form a pseudosurface. -/
theorem not_bowtie : ¬ IsPseudosurfaceWithBoundary
    (![{0, 1}, {0, 2}, {1, 2}, {2, 3}, {2, 4}, {3, 4}] : Fin 6 → Finset (Fin 5))
      ![{0, 1, 2}, {3, 4, 5}] := by
  intro h
  have key : ∀ f g : Fin 2, (∃ e : Fin 6, e ∈ (![{0, 1, 2}, {3, 4, 5}] : Fin 2 → Finset (Fin 6)) f ∧
      e ∈ (![{0, 1, 2}, {3, 4, 5}] : Fin 2 → Finset (Fin 6)) g) → f = g := by decide
  have h1 : ∀ g : Fin 2, ReflTransGen (· = ·) 0 g → g = 0 := fun g hg => by
    induction hg with
    | refl => rfl
    | tail _ hstep ih => exact hstep.symm.trans ih
  exact absurd (h1 1 (ReflTransGen.mono key _ _ (h.faces_joined 0 1))) (by decide)

/-- Three triangles with a common edge do not form a pseudosurface. -/
theorem not_book : ¬ IsPseudosurfaceWithBoundary
    (![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0, 4}, {1, 4}] : Fin 7 → Finset (Fin 5))
      ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}] := by
  intro h
  have h1 := h.encard_le 0
  have h2 : {f : Fin 3 | (0 : Fin 7) ∈ (![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}] :
      Fin 3 → Finset (Fin 7)) f} = Set.univ := by
    ext f
    fin_cases f <;> simp
  rw [h2, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  exact absurd (Nat.cast_le.1 h1) (by decide)

end Published3.Pseudosurface
