/-
The substitution of two simplices of a cell by three.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Substitute
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.LayoutStep

/-!
# Two simplices of a cell by three

When in one orbit of cells two simplices on a triangle are replaced by the three sets round the
segment of their apexes, and the flips stay, the mates of the tetrahedra are carried along: on
every exposed triangle the new set with that triangle takes the place of the old one.  The three
sets need not be simplices.

## Main definitions

* `SpineCalculus.CellFlips.IsSolidStep`, `SpineCalculus.CellFlips.solidSubstitution`

## Main results

* `SpineCalculus.CellFlips.IsSolidStep.isValid`: the substitution respects mates.
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells SpineCalculus.Filling SpineCalculus.EpsteinPenner
open scoped Classical Pointwise

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι}

/-- The substitution of the simplices on the triangle `c` of the cell `A` with apexes `p`. -/
def solidSubstitution (A : Finset ι) (p : Fin 2 → ι) (c : Finset ι) : Substitution ι where
  old j := .inl (A, insert (p j) c)
  pole := p
  base := c
  keep := id
  new s := .inl (A, s)

variable (G S) in
/-- The families `tri'` have the three sets round the segment of the apexes `p` in place of the
two simplices on `c`, in the orbit of `A`, and are those of the layout elsewhere. -/
structure IsSolidStep (L : Layout ι) (tri' : Finset ι → Finset (Finset ι)) (A : Finset ι)
    (p : Fin 2 → ι) (c : Finset ι) : Prop where
  cell : IsCellSet S A
  card : c.card = 3
  pole_ne : p 0 ≠ p 1
  notMem : ∀ j, p j ∉ c
  mem_tri : ∀ j, insert (p j) c ∈ L.tri A
  three_notMem : ∀ s ∈ (solidSubstitution A p c).three, s ∉ L.tri A
  tri_self : tri' A = L.tri A \ {insert (p 0) c, insert (p 1) c} ∪ (solidSubstitution A p c).three
  tri_eq : ∀ B, IsCellSet S B → (∀ g : G, A.image (g • ·) ≠ B) → tri' B = L.tri B
  tri_move : ∀ (g : G) B, IsCellSet S B →
    tri' (B.image (g • ·)) = (tri' B).image (Finset.image (g • ·))

/-- Only one element carries a cell to another. -/
theorem eq_of_cell_image_eq (ρ : S.Action G) {A : Finset ι} (hA : IsCellSet S A) {g g' : G}
    (h : A.image (g • ·) = A.image (g' • ·)) : g = g' := by
  refine (inv_mul_eq_one.1 (ρ.eq_one_of_smul_eq (A := A) (by linarith [hA.four_le_card]) ?_))
  rw [mul_smul, Finset.smul_finset_def (a := g'), ← h, ← Finset.smul_finset_def, inv_smul_smul]

section Three

variable {A c : Finset ι} {p : Fin 2 → ι}

/-- The three sets have four points, meet in three and do not contain the common triangle. -/
theorem three_spec (hc : c.card = 3) (hne : p 0 ≠ p 1) (hp : ∀ j, p j ∉ c) {s : Finset ι}
    (hs : s ∈ (solidSubstitution A p c).three) :
    s.card = 4 ∧ ¬c ⊆ s ∧ ∀ s' ∈ (solidSubstitution A p c).three, s ≠ s' → (s ∩ s').card = 3 := by
  have h5 : (insert (p 0) (insert (p 1) c)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hp]), Finset.card_insert_of_notMem (hp 1), hc]
  simp only [Substitution.three, solidSubstitution, Finset.mem_image] at hs ⊢
  obtain ⟨x, hx, rfl⟩ := hs
  have hmem : ∀ {y}, y ∈ c → y ∈ insert (p 0) (insert (p 1) c) := fun hy =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
  refine ⟨?_, fun h => Finset.notMem_erase x _ (h hx), ?_⟩
  · rw [Finset.card_erase_of_mem (hmem hx), h5]
  · rintro _ ⟨y, hy, rfl⟩ hxy
    have : x ≠ y := fun e => hxy (e ▸ rfl)
    rw [Finset.erase_inter, Finset.inter_erase, Finset.inter_self,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨this, hmem hx⟩),
      Finset.card_erase_of_mem (hmem hy), h5]

end Three

namespace IsSolidStep

variable {L : Layout ι} {tri' : Finset ι → Finset (Finset ι)} {A B c s t : Finset ι}
  {p : Fin 2 → ι} {ρ : S.Action G} (hL : IsLayout S L) (hE : L.IsEquivariant ρ)
  (h : IsSolidStep G S L tri' A p c)

include hE h

/-- The members of the new families are those kept and the translates of the three. -/
theorem mem_tri_iff (hB : IsCellSet S B) : s ∈ tri' B ↔
    (s ∈ L.tri B ∧ (solidSubstitution A p c).Kept G (.inl (B, s))) ∨
      ∃ g : G, A.image (g • ·) = B ∧ ∃ s₀ ∈ (solidSubstitution A p c).three,
        s₀.image (g • ·) = s := by
  by_cases e : ∃ g : G, A.image (g • ·) = B
  · obtain ⟨g, rfl⟩ := e
    have hone : ∀ g' : G, A.image (g' • ·) = A.image (g • ·) → g' = g := fun g' =>
      eq_of_cell_image_eq ρ h.cell
    rw [h.tri_move g A h.cell, h.tri_self, hE.tri g A h.cell, Finset.image_union,
      Finset.mem_union, Finset.image_sdiff _ _ (Finset.image_injective (MulAction.injective g)),
      Finset.mem_sdiff, Finset.mem_image (s := (solidSubstitution A p c).three)]
    refine or_congr (and_congr_right fun _ => ?_)
      ⟨fun hh => ⟨g, rfl, hh⟩, fun ⟨g', hg', hh⟩ => hone g' hg' ▸ hh⟩
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro hn g' j he
      simp only [solidSubstitution, moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq,
        Prod.mk.injEq] at he
      obtain rfl := hone g' he.1
      refine hn ?_
      fin_cases j
      exacts [Or.inl (he.2.symm.trans (Finset.image_insert _ _ _)),
        Or.inr (he.2.symm.trans (Finset.image_insert _ _ _))]
    · rintro hk (rfl | rfl)
      · exact hk g 0 (by simp [solidSubstitution, moveNode, Finset.image_insert])
      · exact hk g 1 (by simp [solidSubstitution, moveNode, Finset.image_insert])
  · rw [h.tri_eq B hB (not_exists.1 e)]
    refine ⟨fun hs => .inl ⟨hs, fun g j he => e ⟨g, ?_⟩⟩, fun hh => hh.elim And.left
      fun ⟨g, hg, _⟩ => absurd ⟨g, hg⟩ e⟩
    simp only [solidSubstitution, moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq,
      Prod.mk.injEq] at he
    exact he.1

omit hE in
/-- A replacement of a simplex is a set of the same cell. -/
theorem exists_of_replaces (hE : L.IsEquivariant ρ) (hB : IsCellSet S B) (hs : s ∈ L.tri B)
    (hts : t ⊆ s) {w : Node ι}
    (hw : (solidSubstitution A p c).Replaces G (.inl (B, s)) t w) :
    ∃ s' ∈ tri' B, w = .inl (B, s') ∧ t ⊆ s' := by
  rcases hw with ⟨hk, rfl⟩ | ⟨g, j, s₀, hs₀, he, rfl, hts'⟩
  · exact ⟨s, (h.mem_tri_iff hE hB).2 (.inl ⟨hs, hk⟩), rfl, hts⟩
  · simp only [solidSubstitution, moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq,
      Prod.mk.injEq] at he
    refine ⟨_, (h.mem_tri_iff hE hB).2 (.inr ⟨g, he.1.symm, s₀, hs₀, rfl⟩), ?_, hts'⟩
    rw [he.1]
    rfl

omit hE h in
/-- A flat tetrahedron stays. -/
theorem eq_of_replaces {F : Finset ι} {j : ℕ} {w : Node ι}
    (hw : (solidSubstitution A p c).Replaces G (.inr (F, j)) t w) : w = .inr (F, j) := by
  rcases hw with ⟨-, rfl⟩ | ⟨g, j', s₀, -, he, -⟩
  · rfl
  · simp [solidSubstitution, moveNode] at he

include hL

/-- **The substitution respects mates.** -/
theorem isValid : (solidSubstitution A p c).IsValid G (L.IsTet S) L.verts (L.Mate S)
    (({L with tri := tri'} : Layout ι).IsTet S) ({L with tri := tri'} : Layout ι).verts
    (({L with tri := tri'} : Layout ι).Mate S) := by
  set L' : Layout ι := {L with tri := tri'} with hL'
  have hverts : L'.verts = L.verts := by
    funext u
    rcases u with ⟨B, s⟩ | ⟨F, j⟩ <;> rfl
  have hspec := fun {s : Finset ι} (hs : s ∈ (solidSubstitution A p c).three) =>
    three_spec h.card h.pole_ne h.notMem hs
  -- a kept simplex is no translate of one of the three
  have hne : ∀ {B s}, s ∈ L.tri B → ∀ (g : G), A.image (g • ·) = B →
      ∀ s₀ ∈ (solidSubstitution A p c).three, s₀.image (g • ·) ≠ s := by
    rintro B s hs g rfl s₀ hs₀ rfl
    rw [hE.tri g A h.cell] at hs
    exact h.three_notMem s₀ hs₀
      ((Finset.image_injective (MulAction.injective g)).mem_finset_image.1 hs)
  have carrier : ∀ {F k t u w}, IsTwoCell S F → L.IsCarrier F k t u →
      (solidSubstitution A p c).Replaces G u t w → L'.IsCarrier F k t w := by
    intro F k t u w hF hu hw
    rw [Layout.IsCarrier.eq_def] at hu ⊢
    cases ho : owner (L.flip F) k t with
    | none =>
      rw [ho] at hu
      obtain ⟨s, hs, hts, rfl⟩ := hu
      obtain ⟨s', hs', rfl, hts'⟩ := h.exists_of_replaces hE (hL.cells F hF).1 hs hts hw
      exact ⟨s', hs', hts', rfl⟩
    | some i =>
      rw [ho] at hu
      subst hu
      exact eq_of_replaces hw
  refine ⟨fun u hu hk => ⟨?_, by rw [hverts]; rfl⟩, fun _ _ _ => rfl, fun s hs => ⟨?_, rfl⟩,
    fun w hw => ?_, fun _ _ _ _ _ _ e => e, ?_, ?_, ?_, ?_⟩
  · rcases u with ⟨B, s⟩ | ⟨F, j⟩
    · exact ⟨hu.1, (h.mem_tri_iff hE hu.1).2 (.inl ⟨hu.2, hk⟩)⟩
    · exact hu
  · refine ⟨h.cell, ?_⟩
    show s ∈ tri' A
    rw [h.tri_self]
    exact Finset.mem_union_right _ hs
  · rcases w with ⟨B, s⟩ | ⟨F, j⟩
    · rcases (h.mem_tri_iff hE hw.1).1 hw.2 with ⟨hs, hk⟩ | ⟨g, rfl, s₀, hs₀, rfl⟩
      · exact .inl ⟨.inl (B, s), ⟨hw.1, hs⟩, hk, rfl⟩
      · exact .inr ⟨g, s₀, hs₀, rfl⟩
    · exact .inl ⟨.inr (F, j), hw, fun g j' e => by simp [solidSubstitution, moveNode] at e, rfl⟩
  · rintro (⟨B, s⟩ | ⟨F, j⟩) g s₀ hs₀ hu - he
    · simp only [solidSubstitution, id, moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq,
        Prod.mk.injEq] at he
      exact hne hu.2 g he.1.symm s₀ hs₀ he.2.symm
    · simp [solidSubstitution, moveNode] at he
  · intro g g' s _ s' _ he
    simp only [solidSubstitution, moveNode, Sum.map_inl, Prod.map_apply, Sum.inl.injEq,
      Prod.mk.injEq] at he
    obtain rfl := eq_of_cell_image_eq ρ h.cell he.1
    exact ⟨rfl, Finset.image_injective (MulAction.injective g) he.2⟩
  · intro s hs s' hs' hss
    have hin : ∀ {s}, s ∈ (solidSubstitution A p c).three → s ∈ tri' A := fun hs => by
      rw [h.tri_self]
      exact Finset.mem_union_right _ hs
    exact .inl (.inner h.cell (hin hs) (hin hs') hss rfl ((hspec hs).2.2 s' hs' hss))
  · intro u u' t hR w w' hw hw'
    have glued : ∀ {u u' w w'}, L.Glued S u u' t →
        (solidSubstitution A p c).Replaces G u t w →
        (solidSubstitution A p c).Replaces G u' t w' → L'.Glued S w w' t := by
      intro u u' w w' hg hw hw'
      cases hg with
      | @inner B s s' _ hB hs hs' hss hi h3 =>
        have hts : t ⊆ s := hi ▸ Finset.inter_subset_left
        have hts' : t ⊆ s' := hi ▸ Finset.inter_subset_right
        obtain ⟨r, hr, hwr, htr⟩ := h.exists_of_replaces hE hB hs hts hw
        obtain ⟨r', hr', hwr', htr'⟩ := h.exists_of_replaces hE hB hs' hts' hw'
        have hcard : ∀ {r}, r ∈ tri' B → r.card = 4 := fun {r} hr => by
          rcases (h.mem_tri_iff hE hB).1 hr with ⟨hr, -⟩ | ⟨g, -, s₀, hs₀, rfl⟩
          · exact hL.card_of_mem_tri hB hr
          · rw [Finset.card_image_of_injective _ (MulAction.injective g), (hspec hs₀).1]
        have hrr : r ≠ r' := by
          rintro rfl
          rcases hw with ⟨-, hwe⟩ | ⟨g, j, s₀, hs₀, he, hwe, ht0⟩
          · rcases hw' with ⟨-, hwe'⟩ | ⟨g', j', s₀', hs₀', he', hwe', -⟩
            · rw [hwr] at hwe
              rw [hwr', show (solidSubstitution A p c).keep (Sum.inl (B, s')) = .inl (B, s') from
                rfl] at hwe'
              simp [solidSubstitution] at hwe hwe'
              exact hss (hwe.symm.trans hwe')
            · rw [hwr] at hwe
              rw [hwr'] at hwe'
              simp [solidSubstitution, moveNode] at hwe hwe'
              exact hne (hwe ▸ hs) g' hwe'.1.symm s₀' hs₀' hwe'.2.symm
          · rcases hw' with ⟨-, hwe'⟩ | ⟨g', j', s₀', hs₀', he', hwe', -⟩
            · rw [hwr] at hwe
              rw [hwr'] at hwe'
              simp [solidSubstitution, moveNode] at hwe hwe'
              exact hne (hwe' ▸ hs') g hwe.1.symm s₀ hs₀ hwe.2.symm
            · simp only [solidSubstitution, moveNode, Sum.map_inl, Prod.map_apply,
                Sum.inl.injEq, Prod.mk.injEq] at he he'
              obtain rfl := eq_of_cell_image_eq ρ h.cell (he.1.symm.trans he'.1)
              -- two different old simplices meet in the common triangle
              have hjj : j ≠ j' := fun e => hss (by rw [he.2, he'.2, e])
              have hsub : t ⊆ c.image (g • ·) := fun x hx => by
                obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (he.2 ▸ hts hx)
                obtain ⟨y', hy', e⟩ := Finset.mem_image.1 (he'.2 ▸ hts' hx)
                obtain rfl := MulAction.injective g e
                refine Finset.mem_image_of_mem _ ?_
                rcases Finset.mem_insert.1 hy with rfl | hy
                · rcases Finset.mem_insert.1 hy' with e | hy'
                  · exfalso
                    refine h.pole_ne ?_
                    fin_cases j <;> fin_cases j' <;> simp_all
                  · exact hy'
                · exact hy
              have heq : t = c.image (g • ·) := Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_image_of_injective _ (MulAction.injective g), h.card, h3])
              refine (hspec hs₀).2.1 ?_
              exact (Finset.image_subset_image_iff (MulAction.injective g)).1 (heq ▸ ht0)
        subst hwr hwr'
        refine .inner hB hr hr' hrr (Finset.eq_of_subset_of_card_le
          (Finset.subset_inter htr htr') ?_).symm h3
        by_contra! hlt
        rw [h3] at hlt
        refine hrr ?_
        have hle := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : r ∩ r' ⊆ r)
          (by rw [hcard hr]; omega)
        exact Finset.eq_of_subset_of_card_le (hle ▸ Finset.inter_subset_right)
          (by rw [hcard hr, hcard hr'])
      | @lay F _ k _ hF hk ht hu =>
        obtain rfl := eq_of_replaces hw'
        exact .lay hF hk ht (carrier hF hu hw)
      | @cap F _ s _ hF ht hu hs hts =>
        obtain ⟨s', hs', rfl, hts'⟩ := h.exists_of_replaces hE (hL.cells F hF).2.1 hs hts hw'
        exact .cap hF ht (carrier hF hu hw) hs' hts'
    exact hR.imp (fun hg => glued hg hw hw') fun hg => glued hg hw' hw

end IsSolidStep

end SpineCalculus.CellFlips

end
