/-
Tests for inverse and orientation-preserving isomorphisms of triangulations.
-/
import Canon.Lemmas.SharedLemmasB.TetrahedralGluings
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.TuraevViro.GluingExamples
import Canon.Published3.Triangulation.OrientedIsomorphism
import Canon.ThreeDIndex.MoveSequence

/-!
# Tests for inverse and orientation-preserving isomorphisms

* The orientation-preserving isomorphisms of ideal triangulations are the relabellings of the
  library.
* Between oriented triangulations an isomorphism treats the orientations of neighbours alike. The
  figure-eight triangulation has isomorphisms onto itself that preserve and that reverse them.
* An isomorphism gives a homeomorphism of the triangulated spaces, and the inverse isomorphism the
  inverse homeomorphism.
-/

namespace Published3.TriangulationIso.OrientationTests

open Equiv Published2.FacePairing TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealExamples

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The inverse isomorphism undoes an isomorphism on the tetrahedra and on their vertices. -/
theorem symm_apply (φ : TriangulationIso T T') (t : T.Tet) (a : Fin 4) :
    φ.symm.tet (φ.tet t) = t ∧ φ.symm.vertex (φ.tet t) (φ.vertex t a) = a := by
  simp

/-- The inverse of the inverse is the isomorphism itself. -/
theorem symm_symm (φ : TriangulationIso T T') : φ.symm.symm = φ :=
  TriangulationIso.ext (Equiv.symm_symm _) (funext fun t => by simp)

/-- The inverse of an orientation-preserving isomorphism preserves the orientation. -/
theorem isOrientationPreserving_symm (φ : TriangulationIso T T') :
    φ.symm.IsOrientationPreserving ↔ φ.IsOrientationPreserving := by
  simp [IsOrientationPreserving, φ.tet.surjective.forall]

/-- Ideal triangulations have an orientation-preserving isomorphism if and only if one is a
relabelling of the other one. -/
theorem exists_iff_isRelabelling {T₁ T₂ : GluedTetrahedra M} (h₁ : ∀ t a, T₁.ideal t a)
    (h₂ : ∀ t a, T₂.ideal t a) :
    (∃ φ : TriangulationIso T₁ T₂, φ.IsOrientationPreserving) ↔ T₁.IsRelabelling T₂ :=
  ⟨fun ⟨φ, hφ⟩ => ⟨φ.tet, φ.vertex, hφ, fun t a =>
      ⟨φ.facePairing_eq (t, a), φ.gluingMap_eq (t, a)⟩⟩,
    fun ⟨e, σ, hσ, h⟩ => ⟨⟨e, σ, fun t a => by simp [h₁, h₂], fun s => (h s.1 s.2).1,
      fun s => (h s.1 s.2).2⟩, hσ⟩⟩

/-- Between oriented triangulations an isomorphism preserves the orientation of a tetrahedron
exactly if it preserves that of its neighbours. -/
theorem sign_vertex_facePairing (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    (φ : TriangulationIso T T') (s : T.Tet × Fin 4) :
    Perm.sign (φ.vertex ((facePairing T).partner s).1) = Perm.sign (φ.vertex s.1) := by
  have h := congrArg Perm.sign (φ.gluingMap_eq s)
  rw [show Perm.sign ((facePairing T').vertexMap _) = -1 from hT'.sign_gluingPerm _ _,
    Perm.sign_mul, Perm.sign_mul,
    show Perm.sign ((facePairing T).vertexMap s) = -1 from hT.sign_gluingPerm _ _,
    Perm.sign_inv] at h
  generalize Perm.sign (φ.vertex ((facePairing T).partner s).1) = x at h ⊢
  generalize Perm.sign (φ.vertex s.1) = y at h ⊢
  revert x y
  decide

/-- The figure-eight triangulation has an orientation-preserving isomorphism onto itself that
exchanges the two tetrahedra. -/
theorem exists_isOrientationPreserving : ∃ φ : TriangulationIso figureEight figureEight,
    (∀ t, φ.tet t = !t) ∧ φ.IsOrientationPreserving := by
  refine ⟨⟨swap false true, fun t => if t then swap 1 2 * swap 0 1 else swap 0 1 * swap 1 2,
    fun _ _ => Iff.rfl, ?_, ?_⟩, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide
  · change ∀ t : Bool, _
    decide +kernel

/-- The figure-eight triangulation has an isomorphism onto itself that keeps both tetrahedra and
reverses their orientations. -/
theorem exists_not_isOrientationPreserving : ∃ φ : TriangulationIso figureEight figureEight,
    (∀ t, φ.tet t = t) ∧ ¬φ.IsOrientationPreserving := by
  refine ⟨⟨Equiv.refl _, fun t => if t then figureEightPerm 2 else figureEightPerm 1,
    fun _ _ => Iff.rfl, ?_, ?_⟩, fun _ => rfl, fun h => absurd (h false) ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The image of a point of a tetrahedron. -/
private def mapPoint (φ : TriangulationIso T T') (p : Σ t, truncatedTetrahedron (T.ideal t)) :
    Σ t, truncatedTetrahedron (T'.ideal t) :=
  ⟨φ.tet p.1, fun a => p.2.1 ((φ.vertex p.1).symm a),
    ⟨fun a => p.2.2.1.1 _, (Equiv.sum_comp (φ.vertex p.1).symm p.2.1).trans p.2.2.1.2⟩,
    fun a ha => p.2.2.2 _ (by rwa [← φ.ideal_iff, Equiv.apply_symm_apply])⟩

/-- The partner and the map of vertices at a side, for a gluing with the same pairings. -/
private theorem partner_eq {g : TetrahedralGluing T.Tet} (hg : T.HasSamePairings g) (t : T.Tet)
    (b : Fin 4) :
    g.partner (t, b) = (facePairing T).partner (t, b) ∧
      g.vertexMap (t, b) = (facePairing T).vertexMap (t, b) := by
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  simp only [facePairing]
  cases i
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact hg f
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    exact SharedLemmasB.TetrahedralGluings.partner_side_true hg f

/-- Two points are glued if their images are. -/
private theorem mk_mapPoint (φ : TriangulationIso T T')
    {p q : Σ t, truncatedTetrahedron (T.ideal t)} (h : GlueStep T.side T.perm T.ideal p q) :
    (Quot.mk _ (mapPoint φ p) : GluedSpace T'.side T'.perm T'.ideal) =
      Quot.mk _ (mapPoint φ q) := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨g', hg'⟩ := T'.exists_tetrahedralGluing
  obtain ⟨b, hb, hq, hc⟩ := (SharedLemmasB.TetrahedralGluings.glued_iff hg p q).2 (.inl h)
  have key : GlueStep T'.side T'.perm T'.ideal (mapPoint φ p) (mapPoint φ q) ∨
      GlueStep T'.side T'.perm T'.ideal (mapPoint φ q) (mapPoint φ p) := by
    rw [← SharedLemmasB.TetrahedralGluings.glued_iff hg']
    simp only [(partner_eq hg _ _).1, (partner_eq hg _ _).2] at hq hc
    refine ⟨φ.vertex p.1 b, ?_, ?_, fun c => ?_⟩
    · exact (congrArg p.2.1 (Equiv.symm_apply_apply _ b)).trans hb
    · rw [(partner_eq hg' _ _).1]
      exact (congrArg Prod.fst (φ.facePairing_eq (p.1, b))).trans (congrArg φ.tet hq)
    · obtain ⟨c, rfl⟩ := (φ.vertex p.1).surjective c
      rw [(partner_eq hg' _ _).2]
      have hg : (facePairing T').vertexMap (φ.tet p.1, φ.vertex p.1 b) (φ.vertex p.1 c) =
          φ.vertex q.1 ((facePairing T).vertexMap (p.1, b) c) := by
        rw [φ.gluingMap_eq (p.1, b), ← hq]
        simp
      exact (congrArg (fun a => q.2.1 ((φ.vertex q.1).symm a)) hg).trans
        ((congrArg q.2.1 (Equiv.symm_apply_apply _ _)).trans
          ((hc c).trans (congrArg p.2.1 (Equiv.symm_apply_apply _ c).symm)))
  exact key.elim (Quot.sound ·) fun h => (Quot.sound h).symm

/-- The map of glued spaces given by an isomorphism. -/
private def mapSpace (φ : TriangulationIso T T') :
    GluedSpace T.side T.perm T.ideal → GluedSpace T'.side T'.perm T'.ideal :=
  Quot.lift (fun p => Quot.mk _ (mapPoint φ p)) fun _ _ h => mk_mapPoint φ h

private theorem continuous_mapSpace (φ : TriangulationIso T T') : Continuous (mapSpace φ) := by
  refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t => ?_))
  dsimp only [mapPoint]
  refine (continuous_sigmaMk (i := φ.tet t)).comp (Continuous.subtype_mk ?_ _)
  exact continuous_pi fun a => (continuous_apply _).comp continuous_subtype_val

private theorem mapSpace_symm (φ : TriangulationIso T T')
    (x : GluedSpace T.side T.perm T.ideal) : mapSpace φ.symm (mapSpace φ x) = x := by
  obtain ⟨t, x⟩ := x
  exact congrArg (Quot.mk _) (Sigma.subtype_ext (by simp [mapPoint])
    (by simp [mapPoint, Perm.inv_def]))

/-- An isomorphism gives a homeomorphism of the triangulated spaces that is affine on each
tetrahedron, and the inverse isomorphism gives the inverse homeomorphism. -/
theorem exists_homeomorph (φ : TriangulationIso T T') : ∃ h : M ≃ₜ M',
    (∀ (t : T.Tet) (x : truncatedTetrahedron (T.ideal t))
      (y : truncatedTetrahedron (T'.ideal (φ.tet t))), (∀ a, y.1 (φ.vertex t a) = x.1 a) →
        h (T.homeo (Quot.mk _ ⟨t, x⟩)) = T'.homeo (Quot.mk _ ⟨φ.tet t, y⟩)) ∧
    ∀ (t : T'.Tet) (x : truncatedTetrahedron (T'.ideal t))
      (y : truncatedTetrahedron (T.ideal (φ.symm.tet t))), (∀ a, y.1 (φ.symm.vertex t a) = x.1 a) →
        h.symm (T'.homeo (Quot.mk _ ⟨t, x⟩)) = T.homeo (Quot.mk _ ⟨φ.symm.tet t, y⟩) := by
  let h : GluedSpace T.side T.perm T.ideal ≃ₜ GluedSpace T'.side T'.perm T'.ideal :=
    { toFun := mapSpace φ
      invFun := mapSpace φ.symm
      left_inv := mapSpace_symm φ
      right_inv := fun x => by simpa only [symm_symm] using mapSpace_symm φ.symm x
      continuous_toFun := continuous_mapSpace φ
      continuous_invFun := continuous_mapSpace φ.symm }
  refine ⟨T.homeo.symm.trans (h.trans T'.homeo), fun t x y hy => ?_, fun t x y hy => ?_⟩
  · refine congrArg T'.homeo ((congrArg h (T.homeo.symm_apply_apply _)).trans ?_)
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
    obtain ⟨a, rfl⟩ := (φ.vertex t).surjective a
    exact (congrArg x.1 (Equiv.symm_apply_apply _ a)).trans (hy a).symm
  · refine congrArg T.homeo ((congrArg h.symm (T'.homeo.symm_apply_apply _)).trans ?_)
    refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
    obtain ⟨a, rfl⟩ := (φ.symm.vertex t).surjective a
    exact (congrArg x.1 (Equiv.symm_apply_apply _ a)).trans (hy a).symm

end Published3.TriangulationIso.OrientationTests
