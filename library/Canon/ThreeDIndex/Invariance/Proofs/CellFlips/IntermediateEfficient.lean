/-
The system between the two substitutions of an interior flip is 1-efficient.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Intermediate
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Linked
import Canon.ThreeDIndex.Invariance.Proofs.Classification.NodeModel
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Subordinate
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.TwoThree

/-!
# 1-efficiency between the two substitutions of an interior flip

The system between the two substitutions has one orbit of flat tetrahedra inside a cell, so it is
subordinate to no decomposition.  Its model is the developed 2–3 move of an unfolded layout: the
angles are non-negative, those of two of the three new tetrahedra and of the two old ones are
positive, so every edge keeps a positive angle and the move keeps 1-efficiency.

## Main results

* `SpineCalculus.Bipyramid.isOneEfficient_subdivide`: a developed move to one flat tetrahedron
  and two positive ones keeps 1-efficiency.
* `SpineCalculus.CellFlips.isOneEfficient_intermediate`: models of the intermediate system are
  1-efficient.
-/

noncomputable section

open Complex Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.SiteCells
  Hyperbolic.CompleteStructure
open SpineCalculus.Filling SpineCalculus.EpsteinPenner SpineCalculus.Realisation
open scoped Manifold Classical OnePoint MatrixGroups

namespace SpineCalculus

/-- A positive angle at a type of edges met by an edge is carried by that edge. -/
theorem LiftSystem.posEdge_of_edgeCount_pos {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} {h : T.IsOrientedIdeal} (D : LiftSystem T h) {w : T.Wedge} {t : T.Tet}
    {j : Fin 3} (he : 0 < T.edgeCount (edgeAtWedge w) t j) (hp : 0 < arg (D.shape t j)) :
    D.PosEdge (edgeAtWedge w) := by
  have hnn : ∀ t j, 0 ≤ arg (D.shape t j) := fun t j => arg_nonneg_iff.2 (D.shape_im_nonneg t j).1
  have hrow : 0 < ∑ w' ∈ wedgeCycle h w, arg (D.shape w'.1 (wedgeType w')) := by
    rw [sum_cycle_eq h (fun t j => arg (D.shape t j)) w]
    exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (hnn _ _)) ⟨t, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (hnn _ _)) ⟨j, Finset.mem_univ _, mul_pos (Nat.cast_pos.2 he) hp⟩⟩
  obtain ⟨w', hw', hpos⟩ := Finset.exists_lt_of_sum_lt
    (lt_of_eq_of_lt Finset.sum_const_zero hrow : ∑ _w' ∈ wedgeCycle h w, (0 : ℝ) < _)
  exact ⟨w', edgeAtWedge_eq_of_sameCycle h (Finset.mem_filter.1 hw').2, hpos⟩

/-- **A developed 2–3 move to one flat tetrahedron and two positive ones keeps 1-efficiency**, if
around every edge before it the angles sum to `2π` and those of the two old tetrahedra are
positive. -/
theorem Bipyramid.isOneEfficient_subdivide {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {G P : Type*} [Group G] [MulAction G P] {D : Development T G P} {emb : P → OnePoint ℂ}
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1) (hemb : Injective emb)
    (hmoeb : ∀ g : G, ∃ A : SL(2, ℂ), ∀ p, emb (g • p) = moebiusAtInfinity A (emb p))
    {B : Bipyramid T} (hB : B.IsGauged D) (hT : T.IsTorusCusped)
    (hT' : (B.subdivide hT.1.1).IsTorusCusped) (heff : T.IsOneEfficient)
    (hinj : ∀ t, Injective (D.vertex t)) (hinj' : ∀ t, Injective (B.newVertex D t))
    (him : ∀ t (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
      0 ≤ (edgeShape (emb ∘ D.vertex t ∘ π)).im)
    (him' : ∀ t (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
      0 ≤ (edgeShape (emb ∘ B.newVertex D t ∘ π)).im)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) *
      arg (edgeShape (emb ∘ D.vertex t ∘ typePerm j)) = 2 * Real.pi)
    (hold : ∀ i (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
      0 < (edgeShape (emb ∘ D.vertex (B.tet i) ∘ π)).im)
    {k₀ : Fin 3} (hnew : ∀ k, k ≠ k₀ → ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 →
      0 < (edgeShape (emb ∘ B.newVertex D (.inr k) ∘ π)).im) :
    (B.subdivide hT.1.1).IsOneEfficient := by
  set E := D.liftSystem hT.1 hfree hemb hmoeb hinj him
  set E' := (B.development hB hT.1.1).liftSystem hT'.1 hfree hemb hmoeb hinj' him'
  have hshape : ∀ t j, E.shape t j = edgeShape (emb ∘ D.vertex t ∘ typePerm j) :=
    D.shape_liftSystem hT.1 hfree hemb hmoeb hinj him
  have hshape' : ∀ t j, E'.shape t j = edgeShape (emb ∘ B.newVertex D t ∘ typePerm j) :=
    (B.development hB hT.1.1).shape_liftSystem hT'.1 hfree hemb hmoeb hinj' him'
  have hsign : ∀ j, Equiv.Perm.sign (typePerm j) = 1 := by decide +kernel
  have harg : ∀ {z : ℂ}, 0 < z.im → 0 < arg z := fun {z} hz =>
    (arg_nonneg_iff.2 hz.le).lt_of_ne fun e => hz.ne' (arg_eq_zero_iff.1 e.symm).2
  have htet : ∀ t, ∑ j, arg (E.shape t j) / Real.pi = 1 := fun t => by
    rw [← Finset.sum_div, E.sum_arg_shape, div_self Real.pi_pos.ne']
  have hsum : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * (arg (E.shape t j) / Real.pi) = 2 :=
    fun e => by
      simp only [hshape, mul_div_assoc', ← Finset.sum_div, hedge e]
      field_simp
  have h0 : ∀ t j, 0 ≤ arg (E'.shape t j) / Real.pi := fun t j =>
    div_nonneg (arg_nonneg_iff.2 (E'.shape_im_nonneg t j).1) Real.pi_pos.le
  set m := B.twoThreeMove hT.1.1
  have hnew' : ∀ k, k ≠ k₀ → ∀ j, 0 < arg (E'.shape (m.newTet k) j) / Real.pi := fun k hk j => by
    rw [hshape']
    exact div_pos (harg (hnew k hk _ (hsign j))) Real.pi_pos
  have hpos : ∀ w, E'.PosEdge (edgeAtWedge w) := fun w => by
    obtain ⟨t, j, hc, hp⟩ := exists_pos_angle_of_twoThree (k₀ := k₀) m htet hsum
      (fun i j => div_pos (harg (by rw [hshape]; exact hold i _ (hsign j))) Real.pi_pos)
      (fun t j => by rw [hshape, hshape']; rfl) h0 hnew' (edgeAtWedge w)
    exact E'.posEdge_of_edgeCount_pos hc ((div_pos_iff_of_pos_right Real.pi_pos).1 hp)
  refine isOneEfficient_of_twoThree m hT hT' heff h0 (fun t => ?_) (fun e => ?_) hnew'
  · rw [← Finset.sum_div, E'.sum_arg_shape, div_self Real.pi_pos.ne']
  · simp only [mul_div_assoc', ← Finset.sum_div, E'.sum_arg_shape_of_posEdge hT' hpos e]
    field_simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

/-- Labels at the points of the sites do not change under the group. -/
theorem edgeShape_cuspPoint_smul (hS : S.IsOriented) (γ : S.Γ) (w : Fin 4 → CuspSite hS g) :
    edgeShape (fun i => cuspPoint hS g (γ • w i)) = edgeShape (cuspPoint hS g ∘ w) := by
  refine (congrArg shapeParameter (funext fun i => ?_)).trans
    (shapeParameter_smul (deckMatrix hS γ) _)
  fin_cases i <;> exact cuspPoint_smul (moebius_deckMatrix hS γ) _

attribute [local instance 2000] decEqPoint

/-- The label of four sites is in the upper half plane exactly for positive determinant, and in
the closed one for non-negative determinant. -/
theorem im_edgeShape_cuspPoint (hS : S.IsOriented) (hk : 0 < k)
    (h : S.IsCuspCoordinates m l g a b) {w : Fin 4 → CuspSite hS g} (hw : Injective w)
    (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = 1) :
    (0 < coneDet ((cuspSites (hΓ := hS) hk h).site ∘ w) →
        0 < (edgeShape (cuspPoint hS g ∘ w ∘ π)).im) ∧
      (0 ≤ coneDet ((cuspSites (hΓ := hS) hk h).site ∘ w) →
        0 ≤ (edgeShape (cuspPoint hS g ∘ w ∘ π)).im) := by
  have hsite : (cuspSites (hΓ := hS) hk h).site ∘ w = fun i => (w i).vec :=
    funext fun i => site_cuspSites ..
  rw [hsite]
  have hiff : ∀ σ : Equiv.Perm (Fin 4), 0 < (edgeShape (cuspPoint hS g ∘ w ∘ σ)).im ↔
      0 < coneDet ((fun i => (w i).vec) ∘ σ) := fun σ => by
    have e := isPositiveTetrahedron_iff_coneDet_pos (v := fun i => (w (σ i)).vec)
      (fun i => (vec_cuspSite_mem _).1) (fun i => (vec_cuspSite_mem _).2.1)
      fun i => (vec_cuspSite_mem _).2.2
    rw [isPositiveTetrahedron_iff_im_pos] at e
    exact ⟨fun hp => e.1 ⟨(cuspPoint_injective (hΓ := hS) h).comp (hw.comp σ.injective), hp⟩,
      fun hp => (e.2 hp).2⟩
  refine ⟨fun hd => (hiff π).2 (by simpa [coneDet_comp, hπ] using hd), fun hd => ?_⟩
  by_contra! hlt
  set τ : Equiv.Perm (Fin 4) := π * Equiv.swap 0 1 with hτ
  have hp := (im_edgeShape_comp_neg_iff (p := cuspPoint hS g ∘ w ∘ τ)
    ((cuspPoint_injective (hΓ := hS) h).comp (hw.comp (Equiv.injective _))) (Equiv.swap 0 1)
    (by decide)).1 (by simpa [hτ, comp_def, Equiv.Perm.mul_apply] using hlt)
  have := (hiff _).1 hp
  rw [coneDet_comp, hτ, map_mul, hπ] at this
  simp at this
  linarith

namespace CellFlips

variable [T2Space M] [CompactSpace M] {hS : S.IsOriented} {h : S.IsCuspCoordinates m l g a b}
  {hk : 0 < k}

/-- **Models of the system between the two substitutions of an interior flip are 1-efficient.** -/
theorem isOneEfficient_intermediate {n : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M n))
    (hg : S.IsEqualVolumeSystem g) {R : Space → Finset (Fin 4 → CuspSite hS g)}
    {L : Layout (CuspSite hS g)} (hR : IsQuadrupleChoice h hk R)
    (hL : IsChoiceLayout h hk R L)
    {tri' tri₁ : Finset (CuspSite hS g) → Finset (Finset (CuspSite hS g))}
    (hL' : IsLayout (cuspSites (hΓ := hS) hk h) { L with tri := tri' })
    {A : Finset (CuspSite hS g)} {q : Fin 4 → CuspSite hS g} {x x' : CuspSite hS g}
    (hf : IsTwoTwo (cuspSites (hΓ := hS) hk h).site A q {x, x'} (L.tri A) (tri' A))
    (hxx : x ≠ x')
    (hs : IsSolidStep S.Γ (cuspSites (hΓ := hS) hk h) L tri₁ A ![q 1, q 3] {x, q 0, q 2})
    {T₁ : GluedTetrahedra M} {D₁ : Development T₁ S.Γ (CuspSite hS g)}
    {node₁ : T₁.Tet → Node (CuspSite hS g)} (hor₁ : T₁.IsOrientedIdeal)
    (hD₁ : IsNodeModel D₁ node₁
      (({ L with tri := tri₁ } : Layout _).IsTet (cuspSites (hΓ := hS) hk h))
      ({ L with tri := tri₁ } : Layout _).verts
      (({ L with tri := tri₁ } : Layout _).Mate (cuspSites (hΓ := hS) hk h)))
    (hpos₁ : ∀ t, IsSolidNode S.Γ A q (node₁ t) →
      0 < coneDet ((cuspSites (hΓ := hS) hk h).site ∘ D₁.vertex t)) :
    T₁.IsOneEfficient := by
  set C := cuspSites (hΓ := hS) hk h
  set ρ := cuspSiteAction (hΓ := hS) hk h
  obtain ⟨Q⟩ := hL.isEquivariant.nonempty_orbitData hL.isLayout
  obtain ⟨T, e, v, hor, H⟩ := exists_unfolding hM hL Q
  have hreal := (H.isLaidOut hL hg hR hor).isRealised
  obtain ⟨hT, heff, -⟩ := properties_of_isSubordinate hS hM (hreal.isSubordinate hg)
  have hLl := hL.isLayout
  have hE := hL.isEquivariant
  have hx : ∀ i, x ≠ q i := fun i e =>
    (hf.apex_notMem_quad hxx).1 (e ▸ Finset.mem_image_of_mem q (Finset.mem_univ i))
  have hmove : ∀ (γ : S.Γ) (u : Node (CuspSite hS g)), (moveNode γ u).isLeft → u.isLeft :=
    fun γ u hu => by rcases u with y | y <;> simp_all [moveNode]
  have hpos0 : ∀ t, (Q.node (H.tetEquiv t)).isLeft →
      0 < coneDet (C.site ∘ H.development.vertex t) := fun t ht => by
    obtain ⟨⟨B, s⟩, hs⟩ := Sum.isLeft_iff.1 ht
    exact H.coneDet_development hs
  obtain ⟨μ, γ, hμ, hγ, hrel, hflat⟩ := exists_boundary_relation (r := x) hx hf
  obtain ⟨κ, B, hB, hmod, hnode, hinj, hpole, hbase, hmodel, hpos⟩ :=
    (hs.isValid hLl hE).exists_developed_bipyramid ρ hE.det_pos (isNodeSystem_layout hLl hE)
      (H.isNodeModel_development hLl hE) hor (fun j => ⟨hs.cell, hs.mem_tri j⟩) (fun _ => rfl)
      hs.card hs.pole_ne hs.notMem hs.mate_old (hs.moveNode_old_ne ρ) (fun u => u.isLeft)
      (IsSolidNode S.Γ A q) hmove hpos0 (fun _ _ _ hu => hu.1) rfl hμ hrel
      fun y hy hnew => (hγ y).lt_of_ne fun e => hnew.2 1 (by
        rw [moveNode_one]
        exact congrArg (fun s => Sum.inl (A, s)) (hflat y hy e.symm).symm)
  set σ := solidSubstitution A ![q 1, q 3] {x, q 0, q 2} with hσ
  set D := H.development.gauge κ
  obtain ⟨hthree, hinj3⟩ := Substitution.three_eq hinj hpole hbase
  -- one of the three new tetrahedra is the quadrilateral, the others are solid
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.1 (show quadSet q ∈ Finset.univ.image
      (fun i : Fin 3 => Finset.univ.image fun c => B.point D (Bipyramid.newName i c)) by
    rw [← hthree, three_eq_coneOn_newPair A hf.injective hx]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hflat0 : coneDet (C.site ∘ B.newVertex D (.inr i₀)) = 0 := by
    obtain ⟨φ, hφ, hφx, -⟩ := hf.exists_apex_form hxx
    by_contra hne
    have hφ0 : φ = 0 := LinearMap.ext_on_range
      ((linearIndependent_of_coneDet_ne_zero hne).span_eq_top_of_card_eq_finrank
        (by simp)) fun c => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show B.newVertex D (.inr i₀) c ∈ quadSet q from
          hi₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c))
        simp [← hi, hφ i]
    simp [hφ0] at hφx
  have hsolid : ∀ i, i ≠ i₀ → 0 < coneDet (C.site ∘ B.newVertex D (.inr i)) := fun i hi =>
    hpos (.inr i) ⟨rfl, fun δ he => by
      simp only [Substitution.subNode, hσ, solidSubstitution, moveNode, Sum.map_inl,
        Prod.map_apply, Sum.inl.injEq, Prod.mk.injEq] at he
      obtain rfl := eq_of_cell_image_eq ρ hs.cell
        (he.1.trans (by simp) : _ = A.image ((1 : S.Γ) • ·))
      simp only [one_smul, Finset.image_id'] at he
      exact hi (hinj3 (he.2.symm.trans hi₀.symm))⟩
  -- the determinants before and after the move
  have hzero : ∀ t, 0 ≤ coneDet (C.site ∘ H.development.vertex t) := fun t => by
    cases hn : Q.node (H.tetEquiv t) with
    | inl p => exact (H.coneDet_development (A := p.1) (s := p.2) hn).le
    | inr p =>
      have htet := Q.isTet (H.tetEquiv t)
      have hv := (Q.isNumbering (H.tetEquiv t)).image_eq
      rw [hn] at htet hv
      refine (hLl.coneDet_flat_eq_zero htet.1 (v := H.development.vertex t) fun c => ?_).ge
      refine hLl.quadSet_flip_subset htet.1 htet.2 (?_ : _ ∈ L.verts (.inr p))
      exact hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hgauge : ∀ t, 0 ≤ coneDet (C.site ∘ D.vertex t) := fun t => by
    rw [show C.site ∘ D.vertex t = ρ.rep (κ t) ∘ (C.site ∘ H.development.vertex t) from
      funext fun c => (ρ.rep_site (κ t) _).symm, coneDet_map]
    exact mul_nonneg (hE.det_pos _).le (hzero t)
  have hold : ∀ i, 0 < coneDet (C.site ∘ D.vertex (B.tet i)) := fun i =>
    coneDet_smul_pos ρ hE.det_pos _ (hpos0 _ (hmove (κ (B.tet i)) _ (by rw [hnode]; rfl)))
  have hnonneg : ∀ t, 0 ≤ coneDet (C.site ∘ B.newVertex D t) := by
    rintro (⟨t, -⟩ | i)
    · exact hgauge t
    · rcases eq_or_ne i i₀ with rfl | hi
      exacts [hflat0.ge, (hsolid i hi).le]
  -- the angles around the edges of the unfolded triangulation
  have hfill := hreal.isFilled
  have hsep := cellsSeparated_isCanonicalCell hS g
  have hedge : ∀ y, ∑ t, ∑ j, (T.edgeCount y t j : ℝ) *
      arg (edgeShape (cuspPoint hS g ∘ D.vertex t ∘ typePerm j)) = 2 * Real.pi := fun y => by
    rw [← sum_arg_shape_edge (h := hor) (hS := hS) (hv := H.hasIdealVertices)
      (hinj := fun N => (injective_and_im_nonneg_of_isFilled hsep hfill N).1)
      (him := fun N => (injective_and_im_nonneg_of_isFilled hsep hfill N).2) hT hsep hfill y]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    refine (edgeShape_cuspPoint_smul hS (κ t) (H.development.vertex t ∘ typePerm j)).trans ?_
    refine Eq.trans (congrArg edgeShape (funext fun c => ?_))
      (LiftSystem.edgeShape_eq _ (e (1, H.tetEquiv t)) _ ?_ (typePerm j))
    · exact (congrArg (cuspPoint hS g) (one_smul _ _).symm).trans (H.vertex _ _ _).symm
    · exact (H.tet_apply_tetEquiv 1 t).trans ((LiftSystem.exists_lift _ t).choose_spec).symm
  have hor' := B.isOrientedIdeal_subdivide hor
  have hT' := hor'.isTorusCusped hM
  have heff' : (B.subdivide hor.1).IsOneEfficient :=
    B.isOneEfficient_subdivide (emb := cuspPoint hS g) (k₀ := i₀)
      (fun δ p p' hpp => eq_one_of_smul_site_eq hS h hk hpp)
      (cuspPoint_injective (hΓ := hS) h)
      (fun δ => ⟨deckMatrix hS δ, cuspPoint_smul (moebius_deckMatrix hS δ)⟩)
      hB hT hT' heff hmod.injective hmodel.injective
      (fun t π hπ => (im_edgeShape_cuspPoint hS hk h (hmod.injective t) π hπ).2 (hgauge t))
      (fun t π hπ => (im_edgeShape_cuspPoint hS hk h (hmodel.injective t) π hπ).2 (hnonneg t))
      hedge
      (fun i π hπ => (im_edgeShape_cuspPoint hS hk h (hmod.injective _) π hπ).1 (hold i))
      fun i hi π hπ =>
        (im_edgeShape_cuspPoint hS hk h (hmodel.injective (.inr i)) π hπ).1 (hsolid i hi)
  obtain ⟨R', -, -⟩ := exists_renumbering_of_isNodeModel
    (isNodeSystem_intermediate hLl hE hL' hf hxx hs) hmodel hD₁ hor' hor₁
    (IsSolidNode S.Γ A q) isSolidNode_of_move (fun u => 0 < coneDet (C.site ∘ u))
    (fun _ π => sign_eq_one_of_coneDet_pos π) (fun δ _ => coneDet_smul_pos ρ hE.det_pos δ)
    hpos hpos₁ fun u hu => exists_reach_intermediate hLl hE hL' hf hxx hs hu
  exact R'.isOneEfficient hT' (hor₁.isTorusCusped hM) heff'

end CellFlips

end SpineCalculus

end
