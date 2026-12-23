import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.LeftUnitNatural

/-!
# The triangle identity of gluing bordisms

Absorbing an identity cylinder between two bordisms into the first or into the second gives
diffeomorphisms which differ only along the lines of the seam, hence isomorphic mapping
cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function CategoryTheory

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold CornerBordism

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d} (W : Bordism X Y) (V : Bordism Y Z)

/-- The inverse of the right unit sends a collar line into the union of the same collar line and
the line of the cylinder over the same point. -/
theorem rightUnit_symm_mem_line (y : Y.carrier) (r : EuclideanHalfSpace 1) :
    (∃ r', (rightUnit W).toDiffeomorph.symm (W.outCollar (y, r)) =
      (W.gluing Y.idCylinder).inl (W.outCollar (y, r'))) ∨
    ∃ u, (rightUnit W).toDiffeomorph.symm (W.outCollar (y, r)) =
      (W.gluing Y.idCylinder).inr (y, u) := by
  rw [rightUnit_symm_outCollar]
  unfold absorbCollar
  split_ifs
  · rcases le_total (absorbCoord (halfLineCoord r)) 0 with h | h
    · exact Or.inl ⟨_, (W.gluing Y.idCylinder).seam_of_nonpos (p := (y, _)) h⟩
    · exact Or.inr ⟨_, (W.gluing Y.idCylinder).seam_of_nonneg (p := (y, _)) h⟩
  · exact Or.inr ⟨_, rfl⟩

/-- The two absorptions of an identity cylinder between two bordisms differ by a diffeomorphism
which is supported in the seam and keeps its lines. -/
theorem isEquivalent_mappingCylinder_triangle :
    CornerBordism.IsEquivalent (mappingCylinder_o (((rightUnit W).comp (Iso.refl V)).symm.trans
        ((assoc W Y.idCylinder V).trans ((Iso.refl W).comp (leftUnit V)))))
      (CornerBordism.refl (W.comp V)) := by
  set R := (rightUnit W).comp (Iso.refl V)
  set L := (assoc W Y.idCylinder V).trans ((Iso.refl W).comp (leftUnit V))
  set G := W.gluing V
  set H := W.gluing Y.idCylinder
  set K := (W.comp Y.idCylinder).gluing V
  have key : ∀ z, (R.symm.trans L).toDiffeomorph (R.toDiffeomorph z) = L.toDiffeomorph z :=
    fun z ↦ congrArg L.toDiffeomorph (R.toDiffeomorph.symm_apply_apply z)
  have hneg : ∀ (y : Y.carrier) (r : EuclideanHalfSpace 1),
      G.seam (y, -halfLineCoord r) = G.inl (W.outCollar (y, r)) := fun y r ↦ by
    rw [G.seam_of_nonpos (neg_nonpos.2 (halfLineCoord_nonneg r))]
    simp [G, Bordism.gluing]
  have hpos : ∀ (y : Y.carrier) (r : EuclideanHalfSpace 1),
      G.seam (y, halfLineCoord r) = G.inr (V.inCollar (y, r)) := fun y r ↦ by
    rw [G.seam_of_nonneg (halfLineCoord_nonneg r)]
    simp [G, Bordism.gluing]
  refine isEquivalent_mappingCylinder_refl_of_bicollar (R.symm.trans L) G.seam_injective
    G.isLocalDiffeomorph_seam (a := 5) (fun x hx ↦ ?_) fun y t ↦ ?_
  · rcases G.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · have hw : w ∉ W.outCollar '' {p | halfLineCoord p.2 ≤ 5} := fun ⟨⟨y, r⟩, hr, he⟩ ↦
        hx ⟨(y, -halfLineCoord r), ⟨mem_univ _, neg_le_neg hr,
          (neg_nonpos.2 (halfLineCoord_nonneg r)).trans (by norm_num)⟩,
          (hneg y r).trans (congrArg G.inl he)⟩
      have hR : R.toDiffeomorph (K.inl (H.inl w)) = G.inl w :=
        congrArg G.inl (rightUnit_inl W hw)
      conv_lhs => rw [← hR]
      exact key _
    · have hv : v ∉ V.inCollar '' {p | halfLineCoord p.2 ≤ 5} := fun ⟨⟨y, r⟩, hr, he⟩ ↦
        hx ⟨(y, halfLineCoord r), ⟨mem_univ _, le_trans (by norm_num) (halfLineCoord_nonneg r), hr⟩,
          (hpos y r).trans (congrArg G.inr he)⟩
      refine (key (K.inr v)).trans ?_
      exact congrArg G.inr (leftUnit_inr V hv)
  · rcases le_total t 0 with ht | ht
    · rw [G.seam_of_nonpos (p := (y, t)) ht]
      have hR : ∀ b, (rightUnit W).toDiffeomorph b = W.outCollar (y, halfLineMk (-t)) →
          R.toDiffeomorph (K.inl b) = G.inl (W.outCollar (y, halfLineMk (-t))) :=
        fun b hb ↦ congrArg G.inl hb
      rcases rightUnit_symm_mem_line W y (halfLineMk (-t)) with ⟨r', h⟩ | ⟨u, h⟩
      · refine ⟨-halfLineCoord r', ?_⟩
        rw [hneg, show G.collar₁ = W.outCollar from rfl,
          ← hR (H.inl (W.outCollar (y, r'))) ((rightUnit W).toDiffeomorph.eq_symm_apply.1 h.symm)]
        exact key _
      · obtain ⟨r', hr'⟩ := leftUnit_mem_line V (x := y) (z := (inGluing V).inl (y, u))
          (Or.inl ⟨u, rfl⟩)
        refine ⟨halfLineCoord r', ?_⟩
        rw [hpos, show G.collar₁ = W.outCollar from rfl,
          ← hR (H.inr (y, u)) ((rightUnit W).toDiffeomorph.eq_symm_apply.1 h.symm)]
        exact (key _).trans (congrArg G.inr hr'.symm)
    · rw [G.seam_of_nonneg (p := (y, t)) ht]
      obtain ⟨r', hr'⟩ := leftUnit_mem_line V (x := y)
        (z := (inGluing V).inr (V.inCollar (y, halfLineMk t))) (Or.inr ⟨_, rfl⟩)
      refine ⟨halfLineCoord r', ?_⟩
      rw [hpos]
      exact (key (K.inr (V.inCollar (y, halfLineMk t)))).trans (congrArg G.inr hr'.symm)

/-- The triangle identity of gluing bordisms. -/
theorem triangle_toCategoryIso :
    (assoc W Y.idCylinder V).toCategoryIso.hom ≫
        ((Iso.refl W).comp (leftUnit V)).toCategoryIso.hom =
      ((rightUnit W).comp (Iso.refl V)).toCategoryIso.hom := by
  rw [← toCategoryIso_trans]
  set R := (rightUnit W).comp (Iso.refl V)
  set L := (assoc W Y.idCylinder V).trans ((Iso.refl W).comp (leftUnit V))
  have h : (R.symm.trans L).toCategoryIso.hom = 𝟙 _ :=
    homMk_sound (isEquivalent_mappingCylinder_triangle W V)
  rw [toCategoryIso_trans] at h
  rw [← cancel_epi R.symm.toCategoryIso.hom, h]
  exact (R.toCategoryIso.inv_hom_id).symm

end Canon.Bordism.Iso
