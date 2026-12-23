/-
The layout data of a flip of two diagonals under two apexes.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Boundary

/-!
# A flip of two diagonals inside a cell

When the diagonals of a flat quadrilateral are exchanged under apexes on both sides in one orbit of
cells, both families arise from one: in the first the two simplices under one apex are replaced by
the three sets round the new diagonal, in the second the two under the other apex by the three
round the old one.  One of the three sets is the quadrilateral.

## Main results

* `SpineCalculus.CellFlips.exists_interiorStep`: the common family and the two substitutions.
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells SpineCalculus.Filling SpineCalculus.EpsteinPenner
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {L : Layout ι}
  {A : Finset ι} {tri' : Finset ι → Finset (Finset ι)} {q : Fin 4 → ι} {r r' : ι}

/-- An equivariant family of sets of cells may be given any value at one cell. -/
theorem exists_tri_eq (ρ : S.Action G) (hA : IsCellSet S A) (X : Finset (Finset ι))
    (tri : Finset ι → Finset (Finset ι)) (htri : ∀ (g : G) B, IsCellSet S B →
      tri (B.image (g • ·)) = (tri B).image (Finset.image (g • ·))) :
    ∃ t : Finset ι → Finset (Finset ι), t A = X ∧
      (∀ B, IsCellSet S B → (∀ g : G, A.image (g • ·) ≠ B) → t B = tri B) ∧
      ∀ (g : G) B, IsCellSet S B → t (B.image (g • ·)) = (t B).image (Finset.image (g • ·)) := by
  let t : Finset ι → Finset (Finset ι) := fun B => if e : ∃ g : G, A.image (g • ·) = B then
    X.image (Finset.image (e.choose • ·)) else tri B
  have hin : ∀ (g : G) B, A.image (g • ·) = B → t B = X.image (Finset.image (g • ·)) := by
    intro g B hg
    have e : ∃ g : G, A.image (g • ·) = B := ⟨g, hg⟩
    rw [show t B = X.image (Finset.image (e.choose • ·)) from dif_pos e,
      eq_of_cell_image_eq ρ hA (e.choose_spec.trans hg.symm)]
  have himage : Finset.image (Finset.image (fun x : ι => x)) X = X := by
    rw [show (fun x : ι => x) = id from rfl,
      show Finset.image (id : ι → ι) = id from funext fun _ => Finset.image_id, Finset.image_id]
  refine ⟨t, (hin 1 A (by simp)).trans (by simpa using himage),
    fun B _ hne => dif_neg (not_exists.2 hne),
    fun g B hB => ?_⟩
  by_cases e : ∃ g' : G, A.image (g' • ·) = B
  · obtain ⟨g', rfl⟩ := e
    rw [hin (g * g') _ (by simp [Finset.image_image, Function.comp_def, mul_smul]),
      hin g' _ rfl, Finset.image_image]
    simp [Finset.image_image, Function.comp_def, mul_smul]
  · have e' : ¬∃ g' : G, A.image (g' • ·) = B.image (g • ·) := fun ⟨g', hg'⟩ => e
      ⟨g⁻¹ * g', by
        simpa [Finset.image_image, Function.comp_def, mul_smul] using
          congrArg (Finset.image (g⁻¹ • ·)) hg'⟩
    rw [show t B = tri B from dif_neg e, show t (B.image (g • ·)) = tri (B.image (g • ·)) from
      dif_neg e', htri g B hB]

/-- Half of a flip under two apexes: the pair under `r` is replaced by the three. -/
theorem isSolidStep_of_apex (hA : IsCellSet S A) (hT : IsConeTriangulation S.site A (L.tri A))
    {T' : Finset (Finset ι)} (hf : IsTwoTwo S.site A q {r, r'} (L.tri A) T')
    (hr : ∀ i, r ≠ q i) (hr' : ∀ i, r' ≠ q i) {tri₁ : Finset ι → Finset (Finset ι)}
    (hoff : ∀ B, IsCellSet S B → (∀ g : G, A.image (g • ·) ≠ B) → tri₁ B = L.tri B)
    (hmove : ∀ (g : G) B, IsCellSet S B →
      tri₁ (B.image (g • ·)) = (tri₁ B).image (Finset.image (g • ·)))
    (hself : tri₁ A =
      L.tri A \ coneOn {r} (oldPair q) ∪ (coneOn {r} (newPair q) ∪ {quadSet q})) :
    IsSolidStep G S L tri₁ A ![q 1, q 3] {r, q 0, q 2} := by
  have hne := fun i j (h : i ≠ j) => hf.injective.ne h
  obtain ⟨U, hU, hU', hTU, -⟩ := hf.rest
  have hsub : ∀ P : Finset (Finset ι), coneOn {r} P ⊆ coneOn {r, r'} P := fun P s hs => by
    obtain ⟨x, hx, h⟩ := mem_coneOn.1 hs
    exact mem_coneOn.2 ⟨x, Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 hx)), h⟩
  refine ⟨hA, Finset.card_eq_three.2 ⟨_, _, _, hr 0, hr 2, hne _ _ (by decide), rfl⟩,
    hne 1 3 (by decide), fun j => ?_, fun j => ?_, fun s hs hmem => ?_, ?_, hoff, hmove⟩
  · fin_cases j <;> simp [(hr _).symm, hf.injective.eq_iff]
  · refine hTU ▸ Finset.mem_union_right _ (hsub _ ?_)
    rw [coneOn_oldPair_eq]
    fin_cases j <;> simp
  · rw [three_eq_coneOn_newPair A hf.injective hr, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with hs | rfl
    · rw [hTU] at hmem
      rcases Finset.mem_union.1 hmem with h | h
      · exact Finset.disjoint_left.1 hU' h (hsub _ hs)
      · obtain ⟨x, hx, t, ht, rfl⟩ := mem_coneOn.1 hs
        obtain ⟨y, hy, t', ht', he⟩ := mem_coneOn.1 h
        have h13 : q 1 ∈ insert y t' ∧ q 3 ∈ insert y t' := by
          rw [he]
          simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> simp
        simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ht' hy
        rcases hy with rfl | rfl <;> rcases ht' with rfl | rfl <;>
          simp [(hr _).symm, (hr' _).symm, hf.injective.eq_iff] at h13
    · exact not_linearIndepOn_quadSet
        (⟨hf.injective, subset_rfl, rfl, hf.ratio⟩ : Filling.IsFlip S.site (oldPair q) _ q)
        (hT.indep _ hmem)
  · rw [hself, three_eq_coneOn_newPair A hf.injective hr, coneOn_oldPair_eq]
    rfl

/-- **A flip under two apexes as two substitutions into one family**: both families of simplices
are carried to one by replacing the two simplices under an apex by the three round the other
diagonal. -/
theorem exists_interiorStep {ρ : S.Action G} (hL : IsLayout S L) (hE : L.IsEquivariant ρ)
    (hstep : IsTriStep (S := S) (G := G) L tri' A) {x x' : ι} {ψ : Space →ₗ[ℝ] ℝ}
    (hψ : ∀ i, ψ (S.site (q i)) = 0) (hpos : 0 < ψ (S.site x)) (hneg : ψ (S.site x') < 0)
    (hf : IsTwoTwo S.site A q {x, x'} (L.tri A) (tri' A)) :
    ∃ tri₁, IsSolidStep G S L tri₁ A ![q 1, q 3] {x, q 0, q 2} ∧
      IsSolidStep G S { L with tri := tri' } tri₁ A ![q 2, q 0] {x', q 1, q 3} ∧
      (∃ (μ : Fin 2 → ℝ) (γ : ι → ℝ), (∀ j, 0 < μ j) ∧
        ∑ j, μ j • S.site (![q 1, q 3] j) = ∑ y ∈ ({x, q 0, q 2} : Finset ι), γ y • S.site y ∧
        ∀ y ∈ ({x, q 0, q 2} : Finset ι),
          (insert (q 1) (insert (q 3) ({x, q 0, q 2} : Finset ι))).erase y ≠ quadSet q → 0 < γ y) ∧
      ∃ (μ : Fin 2 → ℝ) (γ : ι → ℝ), (∀ j, 0 < μ j) ∧
        ∑ j, μ j • S.site (![q 2, q 0] j) = ∑ y ∈ ({x', q 1, q 3} : Finset ι), γ y • S.site y ∧
        ∀ y ∈ ({x', q 1, q 3} : Finset ι),
          (insert (q 2) (insert (q 0) ({x', q 1, q 3} : Finset ι))).erase y ≠ quadSet q →
            0 < γ y := by
  have hA := hstep.cell
  have hx : ∀ i, x ≠ q i := fun i e => hpos.ne' (by rw [e, hψ])
  have hx' : ∀ i, x' ≠ q i := fun i e => hneg.ne (by rw [e, hψ])
  have hxx : x ≠ x' := fun e => (hpos.trans (e ▸ hneg)).false
  obtain ⟨U, hU, hU', hTU, hTU'⟩ := hf.rest
  obtain ⟨tri₁, hself, hoff, hmove⟩ := exists_tri_eq ρ hA
    (L.tri A \ coneOn {x} (oldPair q) ∪ (coneOn {x} (newPair q) ∪ {quadSet q})) L.tri hE.tri
  have hf' : IsTwoTwo S.site A (fun i => q (i + 1)) {x', x} (tri' A) (L.tri A) := by
    rw [Finset.pair_comm]
    exact hf.symm
  have hsplit : ∀ (P : Finset (Finset ι)) (a b : ι),
      coneOn {a, b} P = coneOn {a} P ∪ coneOn {b} P := fun P a b => by
    ext s
    simp [mem_coneOn, or_and_right, exists_or]
  -- off the apex the members of one pair avoid the other
  have hdiff : ∀ {a b : ι}, a ≠ b → (∀ i, a ≠ q i) → ∀ P ∈ [oldPair q, newPair q],
      Disjoint U (coneOn {a, b} P) →
      (U ∪ coneOn {a, b} P) \ coneOn {a} P = U ∪ coneOn {b} P := by
    intro a b hab ha P hP hd
    have hdb : Disjoint (coneOn {b} P) (coneOn {a} P) := by
      refine Finset.disjoint_left.2 fun s hsb hsa => ?_
      obtain ⟨b', hb', t, ht, rfl⟩ := mem_coneOn.1 hsb
      obtain rfl := Finset.mem_singleton.1 hb'
      obtain ⟨a', ha', t', -, e⟩ := mem_coneOn.1 hsa
      obtain rfl := Finset.mem_singleton.1 ha'
      have hmem : a' ∈ insert b' t := e ▸ Finset.mem_insert_self a' t'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;>
        simp only [oldPair, newPair, Finset.mem_insert, Finset.mem_singleton] at ht <;>
        rcases ht with rfl | rfl <;> simp [hab, ha] at hmem
    rw [hsplit] at hd ⊢
    have hda : Disjoint U (coneOn {a} P) := hd.mono_right Finset.subset_union_left
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hda,
      Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hdb]
  refine ⟨tri₁, isSolidStep_of_apex hA (hL.tri_isTriangulation A hA) hf hx hx' hoff hmove hself,
    isSolidStep_of_apex (L := { L with tri := tri' }) hA (hstep.tri_isTriangulation A hA) hf'
      (fun i => hx' _) (fun i => hx _)
      (fun B hB hno => (hoff B hB hno).trans (hstep.tri_eq B hB hno).symm) hmove ?_, ?_, ?_⟩
  · show tri₁ A = tri' A \ _ ∪ _
    rw [hself, oldPair_shift, newPair_shift, quadSet_shift, hTU, hTU',
      hdiff hxx hx _ (by simp) hU, Finset.pair_comm x x',
      hdiff hxx.symm hx' _ (by simp) (Finset.pair_comm x x' ▸ hU')]
    ac_rfl
  · obtain ⟨μ, γ, hμ, hγ, hrel, hflat⟩ := exists_boundary_relation hx hf
    exact ⟨μ, γ, hμ, hrel, fun y hy hne =>
      (hγ y).lt_of_ne fun e => hne (hflat y hy e.symm)⟩
  · obtain ⟨μ, γ, hμ, hγ, hrel, hflat⟩ :=
      exists_boundary_relation (r := x') (fun i => hx' (i + 1)) hf'
    exact ⟨μ, γ, hμ, hrel, fun y hy hne =>
      (hγ y).lt_of_ne fun e => hne ((hflat y hy e.symm).trans quadSet_shift)⟩

end SpineCalculus.CellFlips

end
