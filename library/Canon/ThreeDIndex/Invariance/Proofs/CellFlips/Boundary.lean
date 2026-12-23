/-
The layout data of a flip of two diagonals under one apex.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.FlatStep

/-!
# A flip of two diagonals on the boundary of a cell

When the diagonals of a flat quadrilateral are exchanged under one apex, the quadrilateral lies on
one facet of the cell.  The layout after the change has one flip more there, first or last as the
cell is below or above the facet, and it is the image of the system in which the 2–3 move on the
two simplices under the apex has been made and the flat member is kept.

## Main results

* `SpineCalculus.CellFlips.exists_boundaryStep`: the layout and the intermediate system.
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells TuraevViro SpineCalculus.Filling SpineCalculus.EpsteinPenner
open scoped Classical Pointwise

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {L : Layout ι}
  {A F : Finset ι} {tri' : Finset ι → Finset (Finset ι)} {q : Fin 4 → ι} {r : ι}

/-- A two-dimensional cell of a cell is its intersection with another cell. -/
theorem exists_inter_eq (hL : IsLayout S L) (hA : IsCellSet S A) (hF : IsTwoCell S F)
    (hFA : F ⊆ A) : ∃ B, IsCellSet S B ∧ A ∩ B = F := by
  obtain ⟨h1, h2, -, hi⟩ := hL.cells F hF
  rcases hL.eq_below_or_above hF hA hFA with rfl | rfl
  exacts [⟨_, h2, hi⟩, ⟨_, h1, by rw [Finset.inter_comm, hi]⟩]

omit [Group G] [MulAction G ι] in
/-- The shifted quadrilateral has the same vertices. -/
theorem quadSet_shift : quadSet (fun i => q (i + 1)) = quadSet q := by
  rw [quadSet_eq, quadSet_eq]
  ext
  simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- The five points of a flip under one apex differ. -/
theorem apex_ne (hT : IsConeTriangulation S.site A (L.tri A)) (hA : IsCellSet S A)
    (hf : IsTwoTwo S.site A q {r} (L.tri A) (tri' A)) (i : Fin 4) : r ≠ q i := by
  obtain ⟨U, -, -, hTU, -⟩ := hf.rest
  have key : ∀ {a b c : ι}, ({a, b, c} : Finset ι) ∈ oldPair q → r ≠ a ∧ r ≠ b ∧ r ≠ c := by
    intro a b c habc
    have hs : insert r ({a, b, c} : Finset ι) ∈ L.tri A := hTU ▸ Finset.mem_union_right _
      (mem_coneOn.2 ⟨r, Finset.mem_singleton_self r, _, habc, rfl⟩)
    have h4 : (insert r ({a, b, c} : Finset ι)).card = 4 := by
      rw [hT.card_eq hs, hA.span_eq_top, finrank_top, finrank_space]
    have hn : r ∉ ({a, b, c} : Finset ι) := fun h => by
      rw [Finset.insert_eq_of_mem h] at h4
      exact absurd (Finset.card_le_three (a := a) (b := b) (c := c)) (by omega)
    simpa using hn
  obtain ⟨h0, h1, h2⟩ := key (a := q 0) (b := q 1) (c := q 2) (by simp [oldPair])
  obtain ⟨-, -, h3⟩ := key (a := q 0) (b := q 2) (c := q 3) (by simp [oldPair])
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- **The diagonal between the other poles meets the common triangle in the quadrilateral**: a
positive combination of the poles is one of the triangle, without the apex. -/
theorem exists_boundary_relation {Q : Finset ι} {X X' : Finset (Finset ι)} (hr : ∀ i, r ≠ q i)
    (hf : IsTwoTwo S.site A q Q X X') :
    ∃ (μ : Fin 2 → ℝ) (γ : ι → ℝ), (∀ j, 0 < μ j) ∧ (∀ x, 0 ≤ γ x) ∧
      ∑ j, μ j • S.site (![q 1, q 3] j) = ∑ x ∈ ({r, q 0, q 2} : Finset ι), γ x • S.site x ∧
      ∀ x ∈ ({r, q 0, q 2} : Finset ι), γ x = 0 →
        (insert (q 1) (insert (q 3) ({r, q 0, q 2} : Finset ι))).erase x = quadSet q := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hrel⟩ := hf.ratio
  have h02 : q 0 ≠ q 2 := hf.injective.ne (by decide)
  refine ⟨![β, 1], fun x => if x = q 0 then α else if x = q 2 then γ else 0, ?_, fun x => ?_,
    ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [hβ]
  · dsimp only
    split_ifs <;> linarith
  · rw [Fin.sum_univ_two, Finset.sum_insert (by simp [hr]), Finset.sum_pair h02]
    simp [hr, h02.symm, hrel]
    abel
  · intro x hx h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [quadSet_eq]
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl | rfl) <;> simp [(hr _).symm]
    · simp [hα.ne'] at h0
    · simp [h02.symm, hγ.ne'] at h0

omit [Group G] [MulAction G ι] in
/-- The simplices over the old pair under one apex are those on the triangle of the apex and the
old diagonal. -/
theorem coneOn_oldPair_eq :
    coneOn {r} (oldPair q) = {insert (q 1) {r, q 0, q 2}, insert (q 3) {r, q 0, q 2}} := by
  ext s
  simp only [mem_coneOn, oldPair, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  refine or_congr ?_ ?_ <;> refine eq_comm.trans (Eq.congr_right ?_) <;> ext y <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

omit [Group G] [MulAction G ι] in
/-- The three sets round the new diagonal are the new simplices and the quadrilateral. -/
theorem three_eq_coneOn_newPair (A : Finset ι) (hq : Function.Injective q) (hr : ∀ i, r ≠ q i) :
    (solidSubstitution A ![q 1, q 3] {r, q 0, q 2}).three =
      coneOn {r} (newPair q) ∪ {quadSet q} := by
  have hsets : ∀ i : Fin 4, (insert (q 1) (insert (q 3) ({r, q 0, q 2} : Finset ι))).erase (q i) =
      insert r ((Finset.univ.erase i).image q) := by
    intro i
    have h5 : insert (q 1) (insert (q 3) ({r, q 0, q 2} : Finset ι)) = insert r (quadSet q) := by
      rw [quadSet_eq]
      ext y
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [h5, Finset.erase_insert_of_ne (hr i), quadSet, Finset.image_erase hq]
  have h0 : (Finset.univ.erase (0 : Fin 4)).image q = {q 1, q 2, q 3} := by
    rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]; simp [Finset.image_insert]
  have h2 : (Finset.univ.erase (2 : Fin 4)).image q = {q 0, q 1, q 3} := by
    rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]; simp [Finset.image_insert]
  have hr' : (insert (q 1) (insert (q 3) ({r, q 0, q 2} : Finset ι))).erase r = quadSet q := by
    rw [quadSet_eq]
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl | rfl | rfl) <;> simp [(hr _).symm]
  ext s
  simp only [Substitution.three, solidSubstitution, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.image_insert, Finset.image_singleton, hr', hsets, h0, h2, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_coneOn, newPair, exists_eq_or_imp, exists_eq_left]
  simp only [eq_comm (a := s)]
  tauto

variable {M : Type*} [TopologicalSpace M]

/-- **The layout after a flip under one apex**, and the system after the 2–3 move on the two
simplices under it, whose models are models of that layout. -/
theorem exists_boundaryStep (hL : IsLayout S L) (ρ : S.Action G) (hE : L.IsEquivariant ρ)
    (hstep : IsTriStep (S := S) (G := G) L tri' A)
    (hf : IsTwoTwo S.site A q {r} (L.tri A) (tri' A)) :
    ∃ (L' : Layout ι) (tri₁ : Finset ι → Finset (Finset ι)), IsLayout S L' ∧
      L'.IsEquivariant ρ ∧ L'.tri = tri' ∧
      IsSolidStep G S L tri₁ A ![q 1, q 3] {r, q 0, q 2} ∧
      (∀ (g : G) u, ({L with tri := tri₁} : Layout ι).IsTet S u →
        ({L with tri := tri₁} : Layout ι).IsTet S (moveNode g u)) ∧
      ∀ {T : GluedTetrahedra M} {D : Development T G ι} {node : T.Tet → Node ι},
        IsNodeModel D node (({L with tri := tri₁} : Layout ι).IsTet S)
          ({L with tri := tri₁} : Layout ι).verts (({L with tri := tri₁} : Layout ι).Mate S) →
        ∃ ψ : Node ι → Node ι, IsNodeModel D (ψ ∘ node) (L'.IsTet S) L'.verts (L'.Mate S) ∧
          ∀ u x, ψ u = .inl x → ψ u = u := by
  have hA := hstep.cell
  have hT := hL.tri_isTriangulation A hA
  have hT' := hstep.tri_isTriangulation A hA
  have hr := apex_ne hT hA hf
  obtain ⟨φ, hφq, hφ⟩ := hf.apexes
  obtain ⟨hφr, hφA⟩ : 0 < φ (S.site r) ∧ ∀ i ∈ A, 0 ≤ φ (S.site i) := by
    rcases hφ with ⟨r₁, e, h1, h2⟩ | ⟨r₁, r₂, e, h1, h2⟩
    · exact ⟨Finset.singleton_injective e ▸ h1, h2⟩
    · exfalso
      have e1 : r₁ = r := Finset.mem_singleton.1 (e ▸ Finset.mem_insert_self r₁ {r₂})
      have e2 : r₂ = r := Finset.mem_singleton.1
        (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
      rw [e1] at h1; rw [e2] at h2; linarith
  -- the facet of the quadrilateral
  obtain ⟨U, hU, hU', hTU, hTU'⟩ := hf.rest
  have hqA : ∀ i, q i ∈ A := by
    intro i
    have h : ∀ t ∈ oldPair q, t ⊆ A := fun t ht => fun a ha =>
      hT.subset (insert r t) (hTU ▸ Finset.mem_union_right _
        (mem_coneOn.2 ⟨r, Finset.mem_singleton_self r, t, ht, rfl⟩)) (Finset.mem_insert_of_mem ha)
    fin_cases i
    exacts [h {q 0, q 1, q 2} (by simp [oldPair]) (by simp),
      h {q 0, q 1, q 2} (by simp [oldPair]) (by simp),
      h {q 0, q 1, q 2} (by simp [oldPair]) (by simp),
      h {q 0, q 2, q 3} (by simp [oldPair]) (by simp)]
  obtain ⟨B₀, hB₀, hB₀A, hqAB⟩ := exists_twoCell hL.null hA (φ := φ)
    (fun h => by rw [h] at hφr; simp at hφr) hφA (t := quadSet q)
    (fun a ha => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact hqA i)
    (by rw [quadSet, Finset.card_image_of_injective _ hf.injective]; simp)
    fun a ha => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact hφq i
  set F₀ := A ∩ B₀
  have hF₀ : IsTwoCell S F₀ := ⟨A, B₀, hA, hB₀, hB₀A.symm, rfl, le_trans
    (by rw [quadSet, Finset.card_image_of_injective _ hf.injective]; simp)
    (Finset.card_le_card hqAB)⟩
  have hF₀A : F₀ ⊆ A := Finset.inter_subset_left
  have hqF : ∀ i, q i ∈ F₀ := fun i => hqAB (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h4 : Module.finrank ℝ (Submodule.span ℝ (S.site '' (A : Set ι))) = 4 := by
    rw [hA.span_eq_top, finrank_top, finrank_space]
  have hloc : ∀ F, IsTwoCell S F → F ⊆ A → F ≠ F₀ →
      faceTrace S.site F (tri' A) = faceTrace S.site F (L.tri A) := by
    intro F hF hFA hne
    obtain ⟨B, hB, rfl⟩ := exists_inter_eq hL hA hF hFA
    refine (hf.faceTrace_eq h4 (hL.twoCell_spec hF).2.2.2.2
      (fun a ha => (hA.facetForm_nonneg hB ha).1)
      (fun a ha => (hA.facetForm_nonneg hB ha).2.trans
        ⟨fun h => Finset.mem_inter.2 ⟨ha, h⟩, fun h => (Finset.mem_inter.1 h).2⟩) hT hT' ?_).symm
    intro hall
    have hold : insert r {q 0, q 1, q 2} ∈ L.tri A := hTU ▸ Finset.mem_union_right _
      (mem_coneOn.2 ⟨r, Finset.mem_singleton_self r, _, by simp [oldPair], rfl⟩)
    exact hne (hL.twoCell_unique hF hF₀ hA hFA hF₀A (t := {q 0, q 1, q 2})
      (by simp [Finset.insert_subset_iff, hall]) (by simp [Finset.insert_subset_iff, hqF])
      ((hT.indep _ hold).mono (by simp))
      (Finset.card_eq_three.2 ⟨_, _, _, hf.injective.ne (by decide : (0 : Fin 4) ≠ 1),
        hf.injective.ne (by decide : (0 : Fin 4) ≠ 2),
        hf.injective.ne (by decide : (1 : Fin 4) ≠ 2), rfl⟩))
  -- the intermediate system
  let flat : Finset ι → Finset (Finset ι) := fun B =>
    if e : ∃ g : G, A.image (g • ·) = B then {(quadSet q).image (e.choose • ·)} else ∅
  let tri₁ : Finset ι → Finset (Finset ι) := fun B => tri' B ∪ flat B
  have htri₁ : ∀ B, IsCellSet S B → ∀ s, s ∈ tri₁ B ↔
      s ∈ tri' B ∨ ∃ g : G, A.image (g • ·) = B ∧ (quadSet q).image (g • ·) = s := by
    intro B _ s
    simp only [tri₁, flat, Finset.mem_union]
    refine or_congr_right ?_
    split
    next e =>
      rw [Finset.mem_singleton]
      refine ⟨fun h => ⟨_, e.choose_spec, h.symm⟩, fun ⟨g, h1, h2⟩ => ?_⟩
      rw [← h2, eq_of_cell_image_eq ρ hA (e.choose_spec.trans h1.symm)]
    next e => simpa using fun g h => absurd ⟨g, h⟩ e
  have hmoveTri : ∀ (g : G) B, IsCellSet S B →
      tri₁ (B.image (g • ·)) = (tri₁ B).image (Finset.image (g • ·)) := by
    intro g B hB
    ext s
    rw [htri₁ _ (isCellSet_image ρ hB g).1, hstep.tri_move g B hB, Finset.mem_image,
      Finset.mem_image]
    simp only [htri₁ B hB, or_and_right, exists_or]
    refine or_congr Iff.rfl ⟨fun ⟨g', h1, h2⟩ => ?_, fun ⟨u, ⟨g', h1, h2⟩, e⟩ => ?_⟩
    · refine ⟨(quadSet q).image ((g⁻¹ * g') • ·), ⟨g⁻¹ * g', ?_, rfl⟩, ?_⟩
      · have := congrArg (Finset.image (g⁻¹ • ·)) h1
        simpa [Finset.image_image, Function.comp_def, mul_smul] using this
      · rw [← h2]
        simp [Finset.image_image, Function.comp_def, mul_smul]
    · exact ⟨g * g', by rw [← h1]; simp [Finset.image_image, Function.comp_def, mul_smul],
        by rw [← e, ← h2]; simp [Finset.image_image, Function.comp_def, mul_smul]⟩
  have hmove : ∀ (g : G) u, ({L with tri := tri₁} : Layout ι).IsTet S u →
      ({L with tri := tri₁} : Layout ι).IsTet S (moveNode g u) := by
    rintro g (⟨B, s⟩ | ⟨F, j⟩) hu
    · refine ⟨(isCellSet_image ρ hu.1 g).1, ?_⟩
      show s.image (g • ·) ∈ tri₁ (B.image (g • ·))
      rw [hmoveTri g B hu.1]
      exact Finset.mem_image_of_mem _ hu.2
    · exact (hE.isTet (u := .inr (F, j)) hu g).1
  have hflip := hf.isFlip_faceTrace h4 (hL.twoCell_spec hF₀).2.2.2.2
    (fun a ha => (hA.facetForm_nonneg hB₀ ha).1)
    (fun a ha => (hA.facetForm_nonneg hB₀ ha).2.trans
      ⟨fun h => Finset.mem_inter.2 ⟨ha, h⟩, fun h => (Finset.mem_inter.1 h).2⟩) hT hT' hF₀A hqF
  -- the substitution
  have hne := fun i j (h : i ≠ j) => hf.injective.ne h
  have hcone : ∀ {P : Finset (Finset ι)} {s : Finset ι},
      s ∈ coneOn {r} P ↔ ∃ t ∈ P, insert r t = s := fun {P s} => by simp [mem_coneOn]
  have hold := coneOn_oldPair_eq (q := q) (r := r)
  have hthree := three_eq_coneOn_newPair A hf.injective hr
  have hsolid : IsSolidStep G S L tri₁ A ![q 1, q 3] {r, q 0, q 2} := by
    refine ⟨hA, Finset.card_eq_three.2 ⟨_, _, _, hr 0, hr 2, hne _ _ (by decide), rfl⟩,
      hne 1 3 (by decide), ?_, ?_, ?_, ?_, ?_, hmoveTri⟩
    · intro j
      fin_cases j <;> simp [(hr _).symm, hne _ _ (show (1 : Fin 4) ≠ 0 by decide),
        hne _ _ (show (1 : Fin 4) ≠ 2 by decide), hne _ _ (show (3 : Fin 4) ≠ 0 by decide),
        hne _ _ (show (3 : Fin 4) ≠ 2 by decide)]
    · intro j
      rw [hTU, hold]
      fin_cases j <;> simp
    · intro s hs hmem
      rw [hthree, Finset.mem_union, Finset.mem_singleton] at hs
      rcases hs with hs | rfl
      · rw [hTU] at hmem
        rcases Finset.mem_union.1 hmem with h | h
        · exact Finset.disjoint_left.1 hU' h hs
        · obtain ⟨t, ht, rfl⟩ := hcone.1 hs
          obtain ⟨t', ht', he⟩ := hcone.1 h
          have h1 : q 1 ∈ insert r t' ∧ q 3 ∈ insert r t' := by
            rw [he]
            simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> simp
          simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ht'
          rcases ht' with rfl | rfl <;>
            simp [(hr _).symm, hf.injective.eq_iff] at h1
      · exact not_linearIndepOn_quadSet hflip (hT.indep _ hmem)
    · rw [hthree]
      have e : tri₁ A = tri' A ∪ {quadSet q} := by
        ext s
        rw [htri₁ A hA, Finset.mem_union, Finset.mem_singleton]
        refine or_congr_right ⟨fun ⟨g, h1, h2⟩ => ?_, fun h => ⟨1, by simp, by simp [h]⟩⟩
        rw [← h2, eq_of_cell_image_eq ρ hA (g' := 1) (h1.trans (by simp))]
        simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e, hTU', hTU, ← hold, Finset.union_sdiff_cancel_right hU]
      exact Finset.union_assoc _ _ _
    · intro B hB hno
      ext s
      rw [htri₁ B hB, hstep.tri_eq B hB hno]
      exact or_iff_left fun ⟨g, hg, _⟩ => hno g hg
  rcases hL.eq_below_or_above hF₀ hA hF₀A with hAF | hAF
  · -- below: a first flip, in the other direction
    have hflip' := hf.symm.isFlip_faceTrace h4 (hL.twoCell_spec hF₀).2.2.2.2
      (fun a ha => (hA.facetForm_nonneg hB₀ ha).1)
      (fun a ha => (hA.facetForm_nonneg hB₀ ha).2.trans
        ⟨fun h => Finset.mem_inter.2 ⟨ha, h⟩, fun h => (Finset.mem_inter.1 h).2⟩) hT' hT hF₀A
      fun i => hqF (i + 1)
    obtain ⟨hL', hE'⟩ := isLayout_insertBottom hL hE hstep hF₀ hloc hAF.symm hflip'
    refine ⟨_, tri₁, hL', hE', rfl, hsolid, hmove, fun {T D node} hM => ?_⟩
    refine ⟨_, isNodeModel_bottomNode ρ hL hE hA hF₀
      (q := fun i => q (i + 1)) (by simpa only [quadSet_shift] using htri₁) hAF.symm hL' hE'
      hmove hM, fun u x h => ?_⟩
    unfold bottomNode replaceNode at h ⊢
    split
    · next e => rw [dif_pos e] at h; simp [moveNode] at h
    · next e =>
      rw [dif_neg e] at h
      rcases u with u | u
      · rfl
      · simp at h
  · -- above: a last flip
    obtain ⟨hL', hE'⟩ := isLayout_insertTop hL hE hstep hF₀ hloc hAF.symm hflip
    refine ⟨_, tri₁, hL', hE', rfl, hsolid, hmove, fun {T D node} hM => ?_⟩
    refine ⟨_, isNodeModel_topNode ρ hL hE hA hF₀ htri₁ hAF.symm hL' hmove hM, fun u x h => ?_⟩
    unfold topNode replaceNode at h ⊢
    split
    · next e => rw [dif_pos e] at h; simp [moveNode] at h
    · rfl

end SpineCalculus.CellFlips

end
