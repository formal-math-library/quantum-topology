/-
The system between the two substitutions of an interior flip of two diagonals.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Boundary
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Cases
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.FlatStep
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Models
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.SolidStep
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Bridges

/-!
# The intermediate system of an interior flip

An interior flip exchanges the diagonals of a flat quadrilateral under two apexes.  After the
substitution at the first apex the cell holds the flat quadrilateral as one more member.  On each
triangle it has still at most two members, and on a triangle of a facet one, as there the members
are those of the cell before or after the flip.  So every side of every tetrahedron still has at
most one mate, and mates lead from every tetrahedron to a solid one.

## Main definitions

* `SpineCalculus.CellFlips.IsMixedCell`: what the cells of the system keep of a layout.
* `SpineCalculus.CellFlips.IsSolidNode`: the solid tetrahedra of the system.

## Main results

* `SpineCalculus.CellFlips.isNodeSystem_intermediate`
* `SpineCalculus.CellFlips.exists_reach_intermediate`
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells SpineCalculus.Filling SpineCalculus.EpsteinPenner
open scoped Classical Pointwise

namespace SpineCalculus

/-- A triangle of a cell triangulation lies in at most two simplices. -/
theorem Filling.IsLayout.eq_of_two_neighbours {ι : Type*} [DecidableEq ι] {S : Sites ι}
    {L : Layout ι} (hL : IsLayout S L) {A s s₁ s₂ t : Finset ι} (hA : IsCellSet S A)
    (hs : s ∈ L.tri A) (hs₁ : s₁ ∈ L.tri A) (hs₂ : s₂ ∈ L.tri A) (hne₁ : s₁ ≠ s) (hne₂ : s₂ ≠ s)
    (ht : t.card = 3) (hts : t ⊆ s) (hts₁ : t ⊆ s₁) (hts₂ : t ⊆ s₂) : s₁ = s₂ := by
  have hinter : ∀ {u}, u ∈ L.tri A → u ≠ s → t ⊆ u → s ∩ u = t := fun {u} hu hne htu => by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter hts htu) ?_).symm
    by_contra! hlt
    have h4 := hL.card_of_mem_tri hA hs
    have hle := Finset.card_le_card (Finset.inter_subset_left : s ∩ u ⊆ s)
    have he : s ∩ u = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hne (Finset.eq_of_subset_of_card_le (he ▸ Finset.inter_subset_right)
      (by rw [h4, hL.card_of_mem_tri hA hu])).symm
  rcases hL.exists_twoCell_of_no_neighbour hA hs hts ht with ⟨hu, -⟩ | ⟨hno, -⟩
  · exact hu.unique ⟨hs₁, hne₁, hinter hs₁ hne₁ hts₁⟩ ⟨hs₂, hne₂, hinter hs₂ hne₂ hts₂⟩
  · exact absurd (hinter hs₁ hne₁ hts₁) (hno _ hs₁ hne₁)

namespace CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι}

/-- The cell `B` of `tri₁` has on every triangle at most two members, on a triangle of a facet one,
and there exactly when the layout has one. -/
structure IsMixedCell (S : Sites ι) (L : Layout ι) (tri₁ : Finset ι → Finset (Finset ι))
    (B : Finset ι) : Prop where
  card : ∀ s ∈ tri₁ B, s.card = 4
  eq_of_two : ∀ s ∈ tri₁ B, ∀ s₁ ∈ tri₁ B, ∀ s₂ ∈ tri₁ B, s₁ ≠ s → s₂ ≠ s → ∀ t : Finset ι,
    t.card = 3 → t ⊆ s → t ⊆ s₁ → t ⊆ s₂ → s₁ = s₂
  eq_of_facet : ∀ F, IsTwoCell S F → F ⊆ B → ∀ t : Finset ι, t.card = 3 → t ⊆ F →
    ∀ s ∈ tri₁ B, ∀ s' ∈ tri₁ B, t ⊆ s → t ⊆ s' → s = s'
  exists_iff : ∀ F, IsTwoCell S F → F ⊆ B → ∀ t : Finset ι, t.card = 3 → t ⊆ F →
    ((∃ s ∈ tri₁ B, t ⊆ s) ↔ ∃ s ∈ L.tri B, t ⊆ s)

variable (G) in
/-- A solid tetrahedron of the system: a simplex of a cell that is no translate of the flat one. -/
def IsSolidNode (A : Finset ι) (q : Fin 4 → ι) (u : Node ι) : Prop :=
  u.isLeft ∧ ∀ g : G, moveNode g (.inl (A, quadSet q)) ≠ u

/-- A translate is solid only if the tetrahedron is. -/
theorem isSolidNode_of_move {A : Finset ι} {q : Fin 4 → ι} (g : G) (u : Node ι)
    (h : IsSolidNode G A q (moveNode g u)) : IsSolidNode G A q u := by
  refine ⟨?_, fun g' e => h.2 (g * g') (by rw [moveNode_mul, e])⟩
  have := h.1
  rcases u with x | x <;> simp_all [moveNode]

section Cell

variable {L : Layout ι} {tri' tri₁ : Finset ι → Finset (Finset ι)} {A : Finset ι}
  {q : Fin 4 → ι} {a b : ι}

/-- The two apexes are on opposite sides. -/
theorem IsTwoTwo.exists_apex_form (hf : IsTwoTwo S.site A q {a, b} (L.tri A) (tri' A))
    (hab : a ≠ b) : ∃ φ : Space →ₗ[ℝ] ℝ, (∀ i, φ (S.site (q i)) = 0) ∧ 0 < φ (S.site a) ∧
      φ (S.site b) < 0 := by
  obtain ⟨φ, hφ, hQ⟩ := hf.apexes
  rcases hQ with ⟨r, hr, -⟩ | ⟨r, r', hr, h1, h2⟩
  · have := congrArg Finset.card hr
    rw [Finset.card_pair hab, Finset.card_singleton] at this
    omega
  · have ha : a ∈ ({r, r'} : Finset ι) := hr ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({r, r'} : Finset ι) :=
      hr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨φ, hφ, h1, h2⟩
    · exact ⟨-φ, fun i => by simp [hφ i], by simpa using h2, by simpa using h1⟩
    · exact absurd rfl hab

/-- The apexes differ from the corners. -/
theorem IsTwoTwo.apex_notMem_quad (hf : IsTwoTwo S.site A q {a, b} (L.tri A) (tri' A))
    (hab : a ≠ b) : a ∉ quadSet q ∧ b ∉ quadSet q := by
  obtain ⟨φ, hφ, h1, h2⟩ := hf.exists_apex_form hab
  simp only [quadSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact ⟨fun i e => by simp [← e, hφ] at h1, fun i e => by simp [← e, hφ] at h2⟩

/-- The triangles of the two pairs are four different triangles of the quadrilateral. -/
theorem pair_spec (hq : Function.Injective q) {t : Finset ι}
    (ht : t ∈ oldPair q ∪ newPair q) : t ⊆ quadSet q ∧ t.card = 3 := by
  simp only [oldPair, newPair, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with (rfl | rfl) | rfl | rfl <;>
    exact ⟨by simp [quadSet_eq, Finset.insert_subset_iff],
      Finset.card_eq_three.2
        ⟨_, _, _, hq.ne (by decide), hq.ne (by decide), hq.ne (by decide), rfl⟩⟩

/-- No triangle is in both pairs. -/
theorem disjoint_oldPair_newPair (hq : Function.Injective q) :
    Disjoint (oldPair q) (newPair q) := by
  refine Finset.disjoint_left.2 fun t ho hn => ?_
  have h1 : q 0 ∈ t ∧ q 2 ∈ t := by
    simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl <;> simp
  simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp [hq.eq_iff] at h1

/-- Simplices over different pairs with different apexes have no common triangle. -/
theorem false_of_subset_coneOn (hq : Function.Injective q) {r r' : ι} (hr : r ∉ quadSet q)
    (hne : r ≠ r') (hr'q : r' ∉ quadSet q) {s s' t : Finset ι}
    (hs : s ∈ coneOn {r} (oldPair q) ∧ s' ∈ coneOn {r'} (newPair q) ∨
      s ∈ coneOn {r} (newPair q) ∧ s' ∈ coneOn {r'} (oldPair q))
    (ht : t.card = 3) (hts : t ⊆ s) (hts' : t ⊆ s') : False := by
  obtain ⟨u, u', hu, hu', rfl, rfl, hne'⟩ : ∃ u u', u ∈ oldPair q ∪ newPair q ∧
      u' ∈ oldPair q ∪ newPair q ∧ s = insert r u ∧ s' = insert r' u' ∧ u ≠ u' := by
    have hd := disjoint_oldPair_newPair hq
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      obtain ⟨_, hx, u, hu, rfl⟩ := mem_coneOn.1 h1 <;>
      obtain ⟨_, hy, u', hu', rfl⟩ := mem_coneOn.1 h2 <;>
      rw [Finset.mem_singleton] at hx hy <;> subst hx hy
    · exact ⟨u, u', Finset.mem_union_left _ hu, Finset.mem_union_right _ hu', rfl, rfl,
        fun e => Finset.disjoint_left.1 hd hu (e ▸ hu')⟩
    · exact ⟨u, u', Finset.mem_union_right _ hu, Finset.mem_union_left _ hu', rfl, rfl,
        fun e => Finset.disjoint_left.1 hd (e ▸ hu') hu⟩
  have hrt : r ∉ t := fun h => by
    rcases Finset.mem_insert.1 (hts' h) with e | e
    exacts [hne e, hr ((pair_spec hq hu').1 e)]
  have h1 : t = u := Finset.eq_of_subset_of_card_le
    (fun x hx => (Finset.mem_insert.1 (hts hx)).resolve_left fun e => hrt (e ▸ hx))
    (by rw [(pair_spec hq hu).2, ht])
  have hr't : r' ∉ t := fun h => hr'q ((pair_spec hq hu).1 (h1 ▸ h))
  exact hne' (h1.symm.trans (Finset.eq_of_subset_of_card_le
    (fun x hx => (Finset.mem_insert.1 (hts' hx)).resolve_left fun e => hr't (e ▸ hx))
    (by rw [(pair_spec hq hu').2, ht])))

variable (hL : IsLayout S L) (hL' : IsLayout S {L with tri := tri'})
  (hf : IsTwoTwo S.site A q {a, b} (L.tri A) (tri' A)) (hab : a ≠ b)
  (hs : IsSolidStep G S L tri₁ A ![q 1, q 3] {a, q 0, q 2})

include hf hab hs

/-- The members of the changed cell: the flat one, those kept and the new ones at the apex. -/
theorem mem_intermediate_iff {s : Finset ι} : s ∈ tri₁ A ↔
    s = quadSet q ∨ (s ∈ L.tri A ∧ s ∉ coneOn {a} (oldPair q)) ∨ s ∈ coneOn {a} (newPair q) := by
  have ha' : ∀ i, a ≠ q i := fun i e =>
    (hf.apex_notMem_quad hab).1 (e ▸ Finset.mem_image_of_mem q (Finset.mem_univ i))
  rw [hs.tri_self, three_eq_coneOn_newPair A hf.injective ha', coneOn_oldPair_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- A member that is not flat is a simplex before or after the flip, by its place. -/
theorem mem_tri_of_mem_intermediate {s : Finset ι} (h : s ∈ tri₁ A) (hQ : s ≠ quadSet q) :
    (s ∈ L.tri A ∧ s ∉ coneOn {a} (oldPair q) ∨ s ∈ coneOn {a} (newPair q)) ∧
      (s ∈ coneOn {b} (oldPair q) ∨ s ∈ tri' A) := by
  have h1 := ((mem_intermediate_iff hf hab hs).1 h).resolve_left hQ
  refine ⟨h1, ?_⟩
  obtain ⟨U, -, -, hT, hT'⟩ := hf.rest
  rw [hT']
  rcases h1 with ⟨h1, h2⟩ | h1
  · rw [hT] at h1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact Or.inr (Finset.mem_union_left _ h1)
    obtain ⟨r, hr, u, hu, rfl⟩ := mem_coneOn.1 h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact absurd (mem_coneOn.2 ⟨_, Finset.mem_singleton_self _, u, hu, rfl⟩) h2
    · exact Or.inl (mem_coneOn.2 ⟨_, Finset.mem_singleton_self _, u, hu, rfl⟩)
  · obtain ⟨r, hr, u, hu, rfl⟩ := mem_coneOn.1 h1
    rw [Finset.mem_singleton] at hr
    exact Or.inr (Finset.mem_union_right _
      (mem_coneOn.2 ⟨r, hr ▸ Finset.mem_insert_self a {b}, u, hu, rfl⟩))

/-- Two members on a triangle, neither flat, are both from before or both from after the flip. -/
theorem mem_tri_of_common_triangle {s s' t : Finset ι} (h : s ∈ tri₁ A) (h' : s' ∈ tri₁ A)
    (hQ : s ≠ quadSet q) (hQ' : s' ≠ quadSet q) (ht : t.card = 3) (hts : t ⊆ s) (hts' : t ⊆ s') :
    (s ∈ L.tri A ∧ s' ∈ L.tri A) ∨ (s ∈ tri' A ∧ s' ∈ tri' A) := by
  obtain ⟨ha, hb⟩ := hf.apex_notMem_quad hab
  obtain ⟨h1, h2⟩ := mem_tri_of_mem_intermediate hf hab hs h hQ
  obtain ⟨h1', h2'⟩ := mem_tri_of_mem_intermediate hf hab hs h' hQ'
  by_contra hc
  rcases h1 with ⟨h1, -⟩ | h1
  · rcases h1' with ⟨h1', -⟩ | h1'
    · exact hc (Or.inl ⟨h1, h1'⟩)
    rcases h2 with h2 | h2
    · exact false_of_subset_coneOn hf.injective hb hab.symm ha (Or.inl ⟨h2, h1'⟩) ht hts hts'
    · exact hc (Or.inr ⟨h2, h2'.resolve_left fun e => false_of_subset_coneOn hf.injective ha hab hb
        (Or.inr ⟨h1', e⟩) ht hts' hts'⟩)
  · rcases h2' with h2' | h2'
    · exact false_of_subset_coneOn hf.injective ha hab hb (Or.inr ⟨h1, h2'⟩) ht hts hts'
    · exact hc (Or.inr ⟨h2.resolve_left fun e => false_of_subset_coneOn hf.injective ha hab hb
        (Or.inr ⟨h1, e⟩) ht hts hts, h2'⟩)

include hL hL'

omit hL' in
/-- The flat member reaches into no facet with a triangle. -/
theorem not_subset_quad_of_facet {F t : Finset ι} (hF : IsTwoCell S F) (hFA : F ⊆ A)
    (ht : t.card = 3) (htF : t ⊆ F) : ¬t ⊆ quadSet q := fun htq => by
  obtain ⟨φ, hφ, hzero, -, -, -⟩ := hF.exists_form hL.null hs.cell hFA
  obtain ⟨U, -, -, hT, -⟩ := hf.rest
  have hold : ∀ {r u}, r ∈ ({a, b} : Finset ι) → u ∈ oldPair q → insert r u ∈ L.tri A :=
    fun hr hu => hT ▸ Finset.mem_union_right _ (mem_coneOn.2 ⟨_, hr, _, hu, rfl⟩)
  have hsub := fun r hr u hu => (hL.tri_isTriangulation A hs.cell).subset _ (@hold r u hr hu)
  have h012 := hsub a (by simp) {q 0, q 1, q 2} (by simp [oldPair])
  have h023 := hsub a (by simp) {q 0, q 2, q 3} (by simp [oldPair])
  have hbA := hsub b (by simp) {q 0, q 1, q 2} (by simp [oldPair])
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h012 h023 hbA
  have hmem : ∀ i, q i ∈ A := by
    intro i
    fin_cases i
    exacts [h012.2.1, h012.2.2.1, h012.2.2.2, h023.2.2.2]
  obtain ⟨α, β, γ, hα, hβ, hγ, hr⟩ := hf.ratio
  have e : φ (S.site (q 3)) = α * φ (S.site (q 0)) - β * φ (S.site (q 1)) +
      γ * φ (S.site (q 2)) := by rw [hr]; simp
  have z : ∀ {i}, q i ∈ t → φ (S.site (q i)) = 0 := fun {i} hi => (hzero _ (hmem i)).2 (htF hi)
  have hall : ∀ i, φ (S.site (q i)) = 0 := by
    have hc := mem_pair_of_subset_quadSet hf.injective htq ht
    simp only [oldPair, newPair, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
    have four : ∀ i : Fin 4, φ (S.site (q 0)) = 0 → φ (S.site (q 1)) = 0 → φ (S.site (q 2)) = 0 →
        φ (S.site (q 3)) = 0 → φ (S.site (q i)) = 0 := by
      intro i h0 h1 h2 h3
      fin_cases i
      exacts [h0, h1, h2, h3]
    rcases hc with (rfl | rfl) | rfl | rfl
    · have z0 := z (i := 0) (by simp); have z1 := z (i := 1) (by simp)
      have z2 := z (i := 2) (by simp)
      have z3 : φ (S.site (q 3)) = 0 := by rw [e, z0, z1, z2]; ring
      exact fun i => four i z0 z1 z2 z3
    · have z0 := z (i := 0) (by simp); have z2 := z (i := 2) (by simp)
      have z3 := z (i := 3) (by simp)
      have z1 : φ (S.site (q 1)) = 0 := by
        rw [z0, z2, z3] at e
        exact (mul_eq_zero.1 (by linarith : β * φ (S.site (q 1)) = 0)).resolve_left hβ.ne'
      exact fun i => four i z0 z1 z2 z3
    · have z0 := z (i := 0) (by simp); have z1 := z (i := 1) (by simp)
      have z3 := z (i := 3) (by simp)
      have z2 : φ (S.site (q 2)) = 0 := by
        rw [z0, z1, z3] at e
        exact (mul_eq_zero.1 (by linarith : γ * φ (S.site (q 2)) = 0)).resolve_left hγ.ne'
      exact fun i => four i z0 z1 z2 z3
    · have z1 := z (i := 1) (by simp); have z2 := z (i := 2) (by simp)
      have z3 := z (i := 3) (by simp)
      have z0 : φ (S.site (q 0)) = 0 := by
        rw [z1, z2, z3] at e
        exact (mul_eq_zero.1 (by linarith : α * φ (S.site (q 0)) = 0)).resolve_left hα.ne'
      exact fun i => four i z0 z1 z2 z3
  obtain ⟨ψ, hψ, hψa, hψb⟩ := hf.exists_apex_form hab
  have hind := ((hL.tri_isTriangulation A hs.cell).indep _ (hold (Finset.mem_insert_self a {b})
    (show ({q 0, q 1, q 2} : Finset ι) ∈ oldPair q by simp [oldPair]))).mono
    (Finset.coe_subset.2 (Finset.subset_insert _ _))
  exact not_forall_mem_of_apexes hL.null hF hs.cell hFA hind
    (pair_spec hf.injective (Finset.mem_union_left _ (by simp [oldPair]))).2 h012.1 hbA.1 hψ hψa
    hψb fun i => (hzero _ (hmem i)).1 (hall i)

omit hf hab in
/-- On a facet the simplices before and after the flip have the same triangles. -/
theorem exists_tri_iff {F t : Finset ι} (hF : IsTwoCell S F) (hFA : F ⊆ A) (ht : t.card = 3)
    (htF : t ⊆ F) : (∃ s ∈ L.tri A, t ⊆ s) ↔ ∃ s ∈ tri' A, t ⊆ s := by
  have h : faceTrace S.site F (L.tri A) = faceTrace S.site F (tri' A) := by
    rcases hL.eq_below_or_above hF hs.cell hFA with rfl | rfl
    · exact (hL.stage_zero F hF).symm.trans (hL'.stage_zero F hF)
    · exact (hL.stage_len F hF).symm.trans (hL'.stage_len F hF)
  have h1 := hL.mem_faceTrace (t := t) hF hs.cell
  have h2 := hL'.mem_faceTrace (t := t) hF hs.cell
  rw [h] at h1
  exact ⟨fun e => (h2.1 (h1.2 ⟨htF, ht, e⟩)).2.2, fun e => (h1.1 (h2.2 ⟨htF, ht, e⟩)).2.2⟩

/-- **The changed cell is mixed.** -/
theorem isMixedCell_self : IsMixedCell S L tri₁ A := by
  obtain ⟨ha, hb⟩ := hf.apex_notMem_quad hab
  obtain ⟨U, hUold, hUnew, hT, hT'⟩ := hf.rest
  have hA := hs.cell
  have hcone : ∀ {r : ι} {P : Finset (Finset ι)} {u}, r ∈ ({a, b} : Finset ι) → u ∈ P →
      insert r u ∈ coneOn {a, b} P := fun hr hu => mem_coneOn.2 ⟨_, hr, _, hu, rfl⟩
  refine ⟨fun s h => ?_, ?_, fun F hF hFA t ht htF s h s' h' hts hts' => ?_,
    fun F hF hFA t ht htF => ⟨fun ⟨s, h, hts⟩ => ?_, fun ⟨s, h, hts⟩ => ?_⟩⟩
  · by_cases hQ : s = quadSet q
    · rw [hQ, quadSet, Finset.card_image_of_injective _ hf.injective]
      rfl
    rcases (mem_tri_of_mem_intermediate hf hab hs h hQ).2 with h2 | h2
    · obtain ⟨r, hr, u, hu, rfl⟩ := mem_coneOn.1 h2
      rw [Finset.mem_singleton] at hr
      subst hr
      exact hL.card_of_mem_tri hA
        (hT ▸ Finset.mem_union_right _ (hcone (by simp) hu))
    · exact hL'.card_of_mem_tri hA h2
  · -- members other than the flat one on a triangle of it
    have one : ∀ {s s' t : Finset ι}, s ∈ tri₁ A → s' ∈ tri₁ A → s ≠ quadSet q → s' ≠ quadSet q →
        t.card = 3 → t ⊆ quadSet q → t ⊆ s → t ⊆ s' → s = s' := by
      intro s s' t h h' hQ hQ' ht htq hts hts'
      rcases Finset.mem_union.1 (mem_pair_of_subset_quadSet hf.injective htq ht) with ho | hn
      · have hout : ∀ {x}, x ∈ tri₁ A → x ≠ quadSet q → t ⊆ x →
            x ∈ L.tri A ∧ x ≠ insert a t := by
          intro x hx hxQ htx
          rcases (mem_tri_of_mem_intermediate hf hab hs hx hxQ).1 with ⟨h1, h2⟩ | h1
          · exact ⟨h1, fun e => h2 (mem_coneOn.2 ⟨a, Finset.mem_singleton_self a, t, ho, e.symm⟩)⟩
          · obtain ⟨r, hr, u, hu, rfl⟩ := mem_coneOn.1 h1
            rw [Finset.mem_singleton] at hr
            subst hr
            have : t = u := Finset.eq_of_subset_of_card_le (fun y hy =>
              (Finset.mem_insert.1 (htx hy)).resolve_left fun e => ha (e ▸ htq hy))
              (by rw [(pair_spec hf.injective (Finset.mem_union_right _ hu)).2, ht])
            exact absurd (this ▸ hu) (Finset.disjoint_left.1
              (disjoint_oldPair_newPair hf.injective) ho)
        exact hL.eq_of_two_neighbours hA
          (hT ▸ Finset.mem_union_right _ (hcone (Finset.mem_insert_self a {b}) ho))
          (hout h hQ hts).1 (hout h' hQ' hts').1 (hout h hQ hts).2 (hout h' hQ' hts').2 ht
          (Finset.subset_insert _ _) hts hts'
      · have hout : ∀ {x}, x ∈ tri₁ A → x ≠ quadSet q → t ⊆ x →
            x ∈ tri' A ∧ x ≠ insert b t := by
          intro x hx hxQ htx
          obtain ⟨h1, h2⟩ := mem_tri_of_mem_intermediate hf hab hs hx hxQ
          rcases h2 with h2 | h2
          · obtain ⟨r, hr, u, hu, rfl⟩ := mem_coneOn.1 h2
            rw [Finset.mem_singleton] at hr
            subst hr
            have : t = u := Finset.eq_of_subset_of_card_le (fun y hy =>
              (Finset.mem_insert.1 (htx hy)).resolve_left fun e => hb (e ▸ htq hy))
              (by rw [(pair_spec hf.injective (Finset.mem_union_left _ hu)).2, ht])
            exact absurd hn (Finset.disjoint_left.1
              (disjoint_oldPair_newPair hf.injective) (this ▸ hu))
          refine ⟨h2, fun e => ?_⟩
          subst e
          rcases h1 with ⟨h1, -⟩ | h1
          · rw [hT] at h1
            rcases Finset.mem_union.1 h1 with h1 | h1
            · exact Finset.disjoint_left.1 hUnew h1 (hcone (by simp) hn)
            · obtain ⟨r, hr, u, hu, e⟩ := mem_coneOn.1 h1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              have hbr : b = r := by
                rcases Finset.mem_insert.1 (e.symm ▸ Finset.mem_insert_self b t) with e' | e'
                · exact e'
                · exact absurd ((pair_spec hf.injective (Finset.mem_union_left _ hu)).1 e') hb
              subst hbr
              have : t = u := Finset.eq_of_subset_of_card_le (fun y hy =>
                (Finset.mem_insert.1 (show y ∈ insert b u by
                  rw [e]; exact Finset.mem_insert_of_mem hy)).resolve_left
                  fun e' => hb (htq (e' ▸ hy)))
                (by rw [(pair_spec hf.injective (Finset.mem_union_left _ hu)).2, ht])
              exact Finset.disjoint_left.1 (disjoint_oldPair_newPair hf.injective) hu (this ▸ hn)
          · obtain ⟨r, hr, u, hu, e⟩ := mem_coneOn.1 h1
            rw [Finset.mem_singleton] at hr
            subst hr
            rcases Finset.mem_insert.1 (e ▸ Finset.mem_insert_self r u) with e' | e'
            exacts [hab e', ha (htq e')]
        exact hL'.eq_of_two_neighbours hA
          (show insert b t ∈ tri' A from hT' ▸ Finset.mem_union_right _ (hcone (by simp) hn))
          (hout h hQ hts).1 (hout h' hQ' hts').1 (hout h hQ hts).2 (hout h' hQ' hts').2 ht
          (Finset.subset_insert _ _) hts hts'
    intro s h s₁ h₁ s₂ h₂ hne₁ hne₂ t ht hts hts₁ hts₂
    by_cases hQ : s = quadSet q
    · subst hQ
      exact one h₁ h₂ hne₁ hne₂ ht hts hts₁ hts₂
    by_cases hQ₁ : s₁ = quadSet q
    · by_contra hne
      exact hne₂ (one h₂ h (fun e => hne (hQ₁.trans e.symm)) hQ ht (hQ₁ ▸ hts₁) hts₂ hts)
    by_cases hQ₂ : s₂ = quadSet q
    · exact absurd (one h₁ h hQ₁ hQ ht (hQ₂ ▸ hts₂) hts₁ hts) hne₁
    rcases mem_tri_of_common_triangle hf hab hs h₁ h₂ hQ₁ hQ₂ ht hts₁ hts₂ with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩
    · rcases mem_tri_of_common_triangle hf hab hs h h₁ hQ hQ₁ ht hts hts₁ with
        ⟨a₀, -⟩ | ⟨a₀, b₁⟩
      · exact hL.eq_of_two_neighbours hA a₀ a₁ a₂ hne₁ hne₂ ht hts hts₁ hts₂
      rcases mem_tri_of_common_triangle hf hab hs h h₂ hQ hQ₂ ht hts hts₂ with
        ⟨c₀, -⟩ | ⟨c₀, b₂⟩
      · exact hL.eq_of_two_neighbours hA c₀ a₁ a₂ hne₁ hne₂ ht hts hts₁ hts₂
      · exact hL'.eq_of_two_neighbours hA a₀ b₁ b₂ hne₁ hne₂ ht hts hts₁ hts₂
    · rcases mem_tri_of_common_triangle hf hab hs h h₁ hQ hQ₁ ht hts hts₁ with
        ⟨a₀, b₁⟩ | ⟨a₀, -⟩
      · rcases mem_tri_of_common_triangle hf hab hs h h₂ hQ hQ₂ ht hts hts₂ with
          ⟨c₀, b₂⟩ | ⟨c₀, -⟩
        · exact hL.eq_of_two_neighbours hA a₀ b₁ b₂ hne₁ hne₂ ht hts hts₁ hts₂
        · exact hL'.eq_of_two_neighbours hA c₀ a₁ a₂ hne₁ hne₂ ht hts hts₁ hts₂
      · exact hL'.eq_of_two_neighbours hA a₀ a₁ a₂ hne₁ hne₂ ht hts hts₁ hts₂
  · have hn := not_subset_quad_of_facet hL hf hab hs hF hFA ht htF
    rcases mem_tri_of_common_triangle hf hab hs h h' (fun e => hn (e ▸ hts))
      (fun e => hn (e ▸ hts')) ht hts hts' with ⟨a₀, a₁⟩ | ⟨a₀, a₁⟩
    · exact hL.eq_of_subset_twoCell hF hA hFA htF ht a₀ a₁ hts hts'
    · exact hL'.eq_of_subset_twoCell hF hA hFA htF ht a₀ a₁ hts hts'
  · have hn := not_subset_quad_of_facet hL hf hab hs hF hFA ht htF
    have hQ : s ≠ quadSet q := fun e => hn (e ▸ hts)
    obtain ⟨h1, h2⟩ := mem_tri_of_mem_intermediate hf hab hs h hQ
    rcases h1 with ⟨h1, -⟩ | h1
    · exact ⟨s, h1, hts⟩
    · refine (exists_tri_iff hL hL' hs hF hFA ht htF).2 ⟨s, h2.resolve_left fun e => ?_, hts⟩
      exact false_of_subset_coneOn hf.injective ha hab hb (Or.inr ⟨h1, e⟩) ht hts hts
  · by_cases ho : s ∈ coneOn {a} (oldPair q)
    · obtain ⟨s', h', hts'⟩ := (exists_tri_iff hL hL' hs hF hFA ht htF).1 ⟨s, h, hts⟩
      refine ⟨s', (mem_intermediate_iff hf hab hs).2 ?_, hts'⟩
      rw [hT'] at h'
      rcases Finset.mem_union.1 h' with hU' | h'
      · refine Or.inr (Or.inl ⟨hT ▸ Finset.mem_union_left _ hU', fun e => ?_⟩)
        obtain ⟨r, hr, u, hu, rfl⟩ := mem_coneOn.1 e
        rw [Finset.mem_singleton] at hr
        subst hr
        exact Finset.disjoint_left.1 hUold hU' (hcone (Finset.mem_insert_self _ _) hu)
      · obtain ⟨r, hr, u, hu, rfl⟩ := mem_coneOn.1 h'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Or.inr (Or.inr (mem_coneOn.2 ⟨_, Finset.mem_singleton_self _, u, hu, rfl⟩))
        · exact (false_of_subset_coneOn hf.injective ha hab hb
            (Or.inl ⟨ho, mem_coneOn.2 ⟨_, Finset.mem_singleton_self _, u, hu, rfl⟩⟩) ht hts
            hts').elim
    · exact ⟨s, (mem_intermediate_iff hf hab hs).2 (Or.inr (Or.inl ⟨h, ho⟩)), hts⟩

end Cell

variable {L : Layout ι} {tri' tri₁ : Finset ι → Finset (Finset ι)} {A : Finset ι}
  {q : Fin 4 → ι} {a b : ι} {ρ : S.Action G} (hL : IsLayout S L) (hE : L.IsEquivariant ρ)
  (hL' : IsLayout S {L with tri := tri'})
  (hf : IsTwoTwo S.site A q {a, b} (L.tri A) (tri' A)) (hab : a ≠ b)
  (hs : IsSolidStep G S L tri₁ A ![q 1, q 3] {a, q 0, q 2})

include hL hE hL' hf hab hs

/-- **Every cell of the system is mixed.** -/
theorem isMixedCell {B : Finset ι} (hB : IsCellSet S B) : IsMixedCell S L tri₁ B := by
  by_cases e : ∃ g : G, A.image (g • ·) = B
  swap
  · have heq := hs.tri_eq B hB (not_exists.1 e)
    refine ⟨fun s h => hL.card_of_mem_tri hB (heq ▸ h),
      fun s h s₁ h₁ s₂ h₂ n₁ n₂ t ht a₀ a₁ a₂ => hL.eq_of_two_neighbours hB (heq ▸ h) (heq ▸ h₁)
        (heq ▸ h₂) n₁ n₂ ht a₀ a₁ a₂,
      fun F hF hFB t ht htF s h s' h' a₀ a₁ => hL.eq_of_subset_twoCell hF hB hFB htF ht (heq ▸ h)
        (heq ▸ h') a₀ a₁, fun F hF hFB t ht htF => by rw [heq]⟩
  obtain ⟨g, rfl⟩ := e
  have H := isMixedCell_self hL hL' hf hab hs
  have h1 := hs.tri_move g A hs.cell
  have h2 := hE.tri g A hs.cell
  have hinj : Function.Injective (Finset.image (g • ·) : Finset ι → Finset ι) :=
    Finset.image_injective (MulAction.injective g)
  have hback : ∀ t : Finset ι, (t.image (g⁻¹ • ·)).image (g • ·) = t := fun t => by
    simp [Finset.image_image, Function.comp_def]
  have hsub : ∀ {t s : Finset ι}, t ⊆ s.image (g • ·) → t.image (g⁻¹ • ·) ⊆ s := fun {t s} h =>
    (Finset.image_subset_image_iff (MulAction.injective g)).1 (by rwa [hback])
  have hcard : ∀ t : Finset ι, (t.image (g⁻¹ • ·)).card = t.card := fun t =>
    Finset.card_image_of_injective _ (MulAction.injective g⁻¹)
  have hF : ∀ {F}, IsTwoCell S F → F ⊆ A.image (g • ·) →
      IsTwoCell S (F.image (g⁻¹ • ·)) ∧ F.image (g⁻¹ • ·) ⊆ A :=
    fun hF hFB => ⟨isTwoCell_image ρ hF g⁻¹, hsub hFB⟩
  refine ⟨fun s h => ?_, fun s h s₁ h₁ s₂ h₂ n₁ n₂ t ht a₀ a₁ a₂ => ?_,
    fun F hF' hFB t ht htF s h s' h' a₀ a₁ => ?_, fun F hF' hFB t ht htF => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (h1 ▸ h)
    rw [Finset.card_image_of_injective _ (MulAction.injective g), H.card x hx]
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (h1 ▸ h)
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 (h1 ▸ h₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 (h1 ▸ h₂)
    exact congrArg _ (H.eq_of_two x hx x₁ hx₁ x₂ hx₂ (fun e => n₁ (e ▸ rfl)) (fun e => n₂ (e ▸ rfl))
      _ ((hcard t).trans ht) (hsub a₀) (hsub a₁) (hsub a₂))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (h1 ▸ h)
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (h1 ▸ h')
    exact congrArg _ (H.eq_of_facet _ (hF hF' hFB).1 (hF hF' hFB).2 _ ((hcard t).trans ht)
      (Finset.image_subset_image htF) x hx x' hx' (hsub a₀) (hsub a₁))
  · have := H.exists_iff _ (hF hF' hFB).1 (hF hF' hFB).2 _ ((hcard t).trans ht)
      (Finset.image_subset_image htF)
    rw [h1, h2]
    simp only [Finset.mem_image, exists_exists_and_eq_and]
    constructor <;> rintro ⟨x, hx, hx'⟩
    · obtain ⟨y, hy, hy'⟩ := this.1 ⟨x, hx, hsub hx'⟩
      exact ⟨y, hy, hback t ▸ Finset.image_subset_image hy'⟩
    · obtain ⟨y, hy, hy'⟩ := this.2 ⟨x, hx, hsub hx'⟩
      exact ⟨y, hy, hback t ▸ Finset.image_subset_image hy'⟩

/-- **Each side of each tetrahedron of the system has at most one mate.** -/
theorem isNodeSystem_intermediate :
    IsNodeSystem G (({L with tri := tri₁} : Layout ι).IsTet S)
      ({L with tri := tri₁} : Layout ι).verts (({L with tri := tri₁} : Layout ι).Mate S) := by
  set L₁ : Layout ι := {L with tri := tri₁} with hL₁
  have hE₁ : L₁.IsEquivariant ρ := ⟨hs.tri_move, hE.twoCell, hE.det_pos⟩
  refine ⟨fun g u hu => hE₁.isTet hu g,
    fun g u v t hm => hE₁.mate_of_cells (fun F hF => ⟨(hL.cells F hF).1, (hL.cells F hF).2.1⟩) hm g,
    ?_⟩
  intro u v v' t hu htu ht hv hv'
  have hmix := fun {B} hB => isMixedCell hL hE hL' hf hab hs (B := B) hB
  -- triangles of carriers, exposed or covered, lie on facets
  have hfacet : ∀ {F k}, IsTwoCell S F → k ≤ L.len F → t ∈ L.stage F k →
      t ⊆ F ∧ F ⊆ L.below F ∧ F ⊆ L.above F := fun {F k} hF hk h =>
    ⟨(hL.isTriangulation F hF k hk).subset _ h, (hL.twoCell_spec hF).1, (hL.twoCell_spec hF).2.1⟩
  have hold : ∀ {F k}, IsTwoCell S F → k < L.len F → t ∈ oldPair (L.flip F k) → t ∈ L.stage F k :=
    fun hF hk h => (hL.isFlip _ hF _ hk).old_subset h
  -- nodes at `t` correspond to those of the layout, if `t` is on a facet
  let Rel : Node ι → Node ι → Prop := fun w x => L.IsTet S x ∧ t ⊆ L.verts x ∧
    ((w.isLeft = false ∧ x = w) ∨ ∃ B s s₀, w = .inl (B, s) ∧ x = .inl (B, s₀) ∧ IsCellSet S B ∧
      s ∈ tri₁ B ∧ t ⊆ s ∧ ∃ F, IsTwoCell S F ∧ F ⊆ B ∧ t ⊆ F)
  have hsolid : ∀ {B F s}, IsCellSet S B → IsTwoCell S F → F ⊆ B → t ⊆ F → s ∈ tri₁ B → t ⊆ s →
      ∃ s₀ ∈ L.tri B, t ⊆ s₀ ∧ Rel (.inl (B, s)) (.inl (B, s₀)) := fun hB hF hFB htF hs₁ hts => by
    obtain ⟨s₀, hs₀, hts₀⟩ := ((hmix hB).exists_iff _ hF hFB t ht htF).1 ⟨_, hs₁, hts⟩
    exact ⟨s₀, hs₀, hts₀, ⟨hB, hs₀⟩, hts₀,
      Or.inr ⟨_, _, s₀, rfl, rfl, hB, hs₁, hts, _, hF, hFB, htF⟩⟩
  have hflat : ∀ {F j}, L.IsTet S (.inr (F, j)) → t ⊆ L.verts (.inr (F, j)) →
      Rel (.inr (F, j)) (.inr (F, j)) := fun h h' => ⟨h, h', Or.inl ⟨rfl, rfl⟩⟩
  have carrier : ∀ {F k w}, IsTwoCell S F → k ≤ L.len F → t ∈ L.stage F k →
      L₁.IsCarrier F k t w → ∃ x, L.IsCarrier F k t x ∧ Rel w x := by
    intro F k w hF hk hst hw
    obtain ⟨htF, hFb, -⟩ := hfacet hF hk hst
    rw [Layout.IsCarrier.eq_def] at hw
    cases ho : owner (L.flip F) k t with
    | none =>
      rw [show owner (L₁.flip F) k t = none from ho] at hw
      obtain ⟨s, hs₁, hts, rfl⟩ := hw
      obtain ⟨s₀, hs₀, hts₀, hr⟩ := hsolid (hL.cells F hF).1 hF hFb htF hs₁ hts
      exact ⟨_, by rw [Layout.IsCarrier.eq_def, ho]; exact ⟨s₀, hs₀, hts₀, rfl⟩, hr⟩
    | some i =>
      rw [show owner (L₁.flip F) k t = some i from ho] at hw
      subst hw
      have hc : L.IsCarrier F k t (.inr (F, i)) := by rw [Layout.IsCarrier.eq_def, ho]
      exact ⟨_, hc, hflat (hL.carrier_isTet hF hk hc).1 (hL.carrier_isTet hF hk hc).2⟩
  -- a gluing is inner or one of the layout between corresponding nodes on a facet
  have glued : ∀ {w w'}, L₁.Glued S w w' t →
      (∃ B s s', IsCellSet S B ∧ s ∈ tri₁ B ∧ s' ∈ tri₁ B ∧ s ≠ s' ∧ t ⊆ s ∧ t ⊆ s' ∧
        w = .inl (B, s) ∧ w' = .inl (B, s')) ∨
      ∃ x x', L.Glued S x x' t ∧ Rel w x ∧ Rel w' x' := by
    intro w w' hg
    cases hg with
    | @inner B s s' _ hB h1 h2 hne hi h3 =>
      exact Or.inl ⟨B, s, s', hB, h1, h2, hne, hi ▸ Finset.inter_subset_left,
        hi ▸ Finset.inter_subset_right, rfl, rfl⟩
    | @lay F _ k _ hF hk hkt hc =>
      obtain ⟨x, hx, hr⟩ := carrier hF hk.le (hold hF hk hkt) hc
      refine Or.inr ⟨x, _, .lay hF hk hkt hx, hr, hflat ⟨hF, hk⟩ ?_⟩
      exact (hL.glued_spec (.lay hF hk hkt hx)).2.2.1
    | @cap F _ s _ hF hn hc h1 hts =>
      obtain ⟨htF, -, hFa⟩ := hfacet hF le_rfl hn
      obtain ⟨x, hx, hr⟩ := carrier hF le_rfl hn hc
      obtain ⟨s₀, hs₀, hts₀, hr'⟩ := hsolid (hL.cells F hF).2.1 hF hFa htF h1 hts
      exact Or.inr ⟨x, _, .cap hF hn hx hs₀ hts₀, hr, hr'⟩
  have mate : ∀ {w}, L₁.Mate S u w t →
      (∃ B s s', IsCellSet S B ∧ s ∈ tri₁ B ∧ s' ∈ tri₁ B ∧ s ≠ s' ∧ t ⊆ s ∧ t ⊆ s' ∧
        u = .inl (B, s) ∧ w = .inl (B, s')) ∨
      ∃ x x', L.Mate S x x' t ∧ Rel u x ∧ Rel w x' := by
    rintro w (hg | hg) <;>
      rcases glued hg with ⟨B, s, s', hB, h1, h2, hne, h3, h4, e, e'⟩ | ⟨x, x', hx, hr, hr'⟩
    · exact Or.inl ⟨B, s, s', hB, h1, h2, hne, h3, h4, e, e'⟩
    · exact Or.inr ⟨x, x', Or.inl hx, hr, hr'⟩
    · exact Or.inl ⟨B, s', s, hB, h2, h1, hne.symm, h4, h3, e', e⟩
    · exact Or.inr ⟨x', x, Or.inr hx, hr', hr⟩
  -- no inner gluing on a facet
  have hexcl : ∀ {B s s' x}, IsCellSet S B → s ∈ tri₁ B → s' ∈ tri₁ B → s ≠ s' → t ⊆ s → t ⊆ s' →
      u = .inl (B, s) → Rel u x → False := by
    rintro B s s' x hB h1 h2 hne h3 h4 rfl
      ⟨-, -, ⟨h, -⟩ | ⟨B', _, _, e, -, -, -, -, F, hF, hFB, htF⟩⟩
    · simp at h
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inl.inj e)
      exact hne ((hmix hB).eq_of_facet F hF hFB t ht htF s h1 s' h2 h3 h4)
  rcases mate hv with ⟨B, s, s₁, hB, h1, h2, hne, h3, h4, rfl, rfl⟩ | ⟨x, y, hxy, hrx, hry⟩
  · rcases mate hv' with ⟨B', s', s₂, -, -, g2, gne, -, g4, e, rfl⟩ | ⟨x', y', -, hrx', -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj e)
      exact congrArg (fun s => Sum.inl (B, s))
        ((hmix hB).eq_of_two s h1 s₁ h2 s₂ g2 hne.symm gne.symm t ht h3 h4 g4)
    · exact (hexcl hB h1 h2 hne h3 h4 rfl hrx').elim
  rcases mate hv' with ⟨B, s, s', hB, h1, h2, hne, h3, h4, e, -⟩ | ⟨x', y', hxy', hrx', hry'⟩
  · exact (hexcl hB h1 h2 hne h3 h4 e hrx).elim
  -- corresponding nodes determine each other
  have uniq : ∀ {w x x'}, Rel w x → Rel w x' → x = x' := by
    rintro w x x' ⟨hx, hxt, ha⟩ ⟨hx', hxt', hb⟩
    rcases ha with ⟨hw, rfl⟩ | ⟨B, s, s₀, rfl, rfl, hB, -, -, F, hF, hFB, htF⟩
    · rcases hb with ⟨-, rfl⟩ | ⟨_, _, _, rfl, -⟩
      exacts [rfl, by simp at hw]
    · rcases hb with ⟨hw, -⟩ | ⟨B', s', s₀', e, rfl, -⟩
      · simp at hw
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inl.inj e)
      exact congrArg (fun s => Sum.inl (B, s))
        (hL.eq_of_subset_twoCell hF hB hFB htF ht hx.2 hx'.2 hxt hxt')
  have uniq' : ∀ {w w' x}, Rel w x → Rel w' x → w = w' := by
    rintro w w' x ⟨-, -, ha⟩ ⟨-, -, hb⟩
    rcases ha with ⟨hw, rfl⟩ | ⟨B, s, s₀, rfl, rfl, hB, hs₁, hts, F, hF, hFB, htF⟩
    · rcases hb with ⟨-, rfl⟩ | ⟨_, _, _, -, rfl, -⟩
      exacts [rfl, by simp at hw]
    · rcases hb with ⟨hw, rfl⟩ | ⟨B', s', s₀', rfl, e, -, hs₁', hts', -⟩
      · simp at hw
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inl.inj e)
      exact congrArg (fun s => Sum.inl (B, s))
        ((hmix hB).eq_of_facet F hF hFB t ht htF s hs₁ s' hs₁' hts hts')
  obtain rfl := uniq hrx hrx'
  obtain rfl := (hL.existsUnique_mate hrx.1 hrx.2.1 ht).unique hxy hxy'
  exact uniq' hry hry'

/-- **Every tetrahedron of the system is led to a solid one by mates.** -/
theorem exists_reach_intermediate {u : Node ι}
    (hu : ({L with tri := tri₁} : Layout ι).IsTet S u) :
    ∃ w, IsSolidNode G A q w ∧ Relation.ReflTransGen
      (fun x y => ∃ t, t ⊆ ({L with tri := tri₁} : Layout ι).verts x ∧ t.card = 3 ∧
        ({L with tri := tri₁} : Layout ι).Mate S x y t) u w := by
  set L₁ : Layout ι := {L with tri := tri₁} with hL₁
  have hR := isNodeSystem_intermediate hL hE hL' hf hab hs
  have hq := hf.injective
  obtain ⟨ha, hb⟩ := hf.apex_notMem_quad hab
  -- the flat tetrahedron is glued to a new solid one
  have ha' : ∀ i, a ≠ q i := fun i e => ha (e ▸ Finset.mem_image_of_mem q (Finset.mem_univ i))
  have hQ : quadSet q ∈ (solidSubstitution A ![q 1, q 3] {a, q 0, q 2}).three := by
    rw [three_eq_coneOn_newPair A hq ha']
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  set n : Finset ι := insert a {q 0, q 1, q 3} with hn
  have hn3 : n ∈ (solidSubstitution A ![q 1, q 3] {a, q 0, q 2}).three := by
    rw [three_eq_coneOn_newPair A hq ha']
    exact Finset.mem_union_left _ (mem_coneOn.2 ⟨a, Finset.mem_singleton_self a, _,
      by simp [newPair], rfl⟩)
  have hne : quadSet q ≠ n := fun e => ha (e ▸ Finset.mem_insert_self _ _)
  have hspec := (three_spec hs.card hs.pole_ne hs.notMem hQ).2.2 n hn3 hne
  have hglue : L₁.Mate S (.inl (A, quadSet q)) (.inl (A, n)) (quadSet q ∩ n) :=
    (hs.isValid hL hE).inner _ hQ _ hn3 hne
  have hsolid : ∀ {B s}, IsCellSet S B → s ∈ tri₁ B →
      ∃ w, IsSolidNode G A q w ∧ Relation.ReflTransGen
        (fun x y => ∃ t, t ⊆ L₁.verts x ∧ t.card = 3 ∧ L₁.Mate S x y t) (.inl (B, s)) w := by
    intro B s hB h1
    by_cases e : ∃ g : G, moveNode g (.inl (A, quadSet q)) = Sum.inl (B, s)
    · obtain ⟨g, hg⟩ := e
      refine ⟨moveNode g (.inl (A, n)), ⟨rfl, fun g' e' => ?_⟩, .single
        ⟨(quadSet q ∩ n).image (g • ·), ?_, ?_, ?_⟩⟩
      · simp only [moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at e'
        obtain rfl := eq_of_cell_image_eq ρ hs.cell e'.1
        exact hne (Finset.image_injective (MulAction.injective g') e'.2)
      · rw [← hg]
        exact Finset.image_subset_image Finset.inter_subset_left
      · rw [Finset.card_image_of_injective _ (MulAction.injective g), hspec]
      · rw [← hg]
        exact hR.rel_move g _ _ _ hglue
    · exact ⟨_, ⟨rfl, not_exists.1 e⟩, .refl⟩
  rcases u with ⟨B, s⟩ | ⟨F, j⟩
  · exact hsolid hu.1 hu.2
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨hF, hj⟩ := hu
    set t : Finset ι := {L.flip F j 0, L.flip F j 1, L.flip F j 2}
    have ht : t ∈ oldPair (L.flip F j) := by simp [oldPair, t]
    have hts : t ∈ L.stage F j := (hL.isFlip F hF j hj).old_subset ht
    have h3 := hL.card_of_mem_stage hF hj.le hts
    have hsub : t ⊆ L₁.verts (.inr (F, j)) := by
      show t ⊆ quadSet (L.flip F j)
      simp [t, quadSet_eq, Finset.insert_subset_iff]
    obtain ⟨c, hc, -⟩ := hL.carrier_spec hF hj.le hts
    rw [Layout.IsCarrier.eq_def] at hc
    cases ho : owner (L.flip F) j t with
    | none =>
      rw [ho] at hc
      obtain ⟨s, hs₀, hts₀, -⟩ := hc
      have hb₀ := (hL.cells F hF).1
      obtain ⟨s₁, hs₁, hts₁⟩ := ((isMixedCell hL hE hL' hf hab hs hb₀).exists_iff F hF
        (hL.twoCell_spec hF).1 t h3 ((hL.isTriangulation F hF j hj.le).subset _ hts)).2
        ⟨s, hs₀, hts₀⟩
      obtain ⟨w, hw, hpath⟩ := hsolid hb₀ hs₁
      refine ⟨w, hw, .head ⟨t, hsub, h3, Or.inr (.lay hF hj ht ?_)⟩ hpath⟩
      rw [Layout.IsCarrier.eq_def, show owner (L₁.flip F) j t = none from ho]
      exact ⟨s₁, hs₁, hts₁, rfl⟩
    | some i =>
      obtain ⟨w, hw, hpath⟩ := ih i (owner_lt ho).1 ⟨hF, (owner_lt ho).1.trans hj⟩
      refine ⟨w, hw, .head ⟨t, hsub, h3, Or.inr (.lay hF hj ht ?_)⟩ hpath⟩
      rw [Layout.IsCarrier.eq_def, show owner (L₁.flip F) j t = some i from ho]

end CellFlips

end SpineCalculus

end
