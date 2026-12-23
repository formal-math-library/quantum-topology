/-
Tests for the triangulation given by a face pairing and by maps of the tetrahedra.
-/
import Canon.Lemmas.TuraevViro.DoubleSphere
import Canon.Published2.FacePairing
import Canon.Published2.FacePairing.Triangulation

/-!
# Tests for the triangulation given by a face pairing and maps of the tetrahedra

The triangulation has the given face pairing and the given maps, and no ideal vertices.  Conversely
every triangulation without ideal vertices is given by its face pairing and its maps.  The sphere is
triangulated by two tetrahedra with the same boundary.  Constant maps triangulate nothing.
-/

noncomputable section

namespace Published2.FacePairing.TriangulationSanity

open TuraevViro

variable {τ : Type} {M : Type*} [TopologicalSpace M]

/-- The face pairing of the triangulation is the given one. -/
theorem facePairing_triangulation [Fintype τ] [T2Space M] (g : TetrahedralGluing τ)
    (φ : τ → C(stdSimplex ℝ (Fin 4), M)) (h : ∀ x y, g.Glued x y → φ x.1 x.2 = φ y.1 y.2)
    (hb : Function.Bijective (glueMaps g φ h)) :
    facePairing (triangulation g φ h hb) = g :=
  (SharedLemmasB.TetrahedralGluings.existsUnique_hasSamePairings (triangulation g φ h hb)).unique
    (fun f => ⟨(triangulation g φ h hb).neighbourSide_side_false f,
      (triangulation g φ h hb).gluingPerm_side_false f⟩)
    (SharedLemmasB.TetrahedralGluings.hasSamePairings_ofGluing g _)

/-- The triangulation maps the tetrahedra to the space by the given maps, and no vertex is ideal. -/
theorem homeo_triangulation [Fintype τ] [T2Space M] (g : TetrahedralGluing τ)
    (φ : τ → C(stdSimplex ℝ (Fin 4), M)) (h : ∀ x y, g.Glued x y → φ x.1 x.2 = φ y.1 y.2)
    (hb : Function.Bijective (glueMaps g φ h)) :
    (∀ t x, (triangulation g φ h hb).homeo (Quot.mk _ ⟨t, x⟩) = φ t ⟨x.1, x.2.1⟩) ∧
      ∀ t a, ¬(triangulation g φ h hb).ideal t a :=
  ⟨fun _ _ => rfl, fun _ _ => id⟩

/-- Every triangulation without ideal vertices is given by its face pairing and by the maps of its
tetrahedra. -/
theorem exists_triangulation (T : GluedTetrahedra M) (hT : ∀ t a, ¬T.ideal t a) :
    ∃ (φ : T.Tet → C(stdSimplex ℝ (Fin 4), M))
      (h : ∀ x y, (facePairing T).Glued x y → φ x.1 x.2 = φ y.1 y.2)
      (_ : Function.Bijective (glueMaps (facePairing T) φ h)), ∀ t x,
        φ t x = T.homeo (Quot.mk _ ⟨t, x.1, x.2, fun a ha => (hT t a ha).elim⟩) := by
  obtain ⟨e, he⟩ := SharedLemmasB.TetrahedralGluings.exists_homeomorph (g := facePairing T)
    (fun f => ⟨T.neighbourSide_side_false f, T.gluingPerm_side_false f⟩) hT
  refine ⟨fun t => ⟨fun x => e (Quot.mk _ ⟨t, x⟩),
    e.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)⟩,
    fun x y hxy => congrArg e (Quot.sound hxy), ?_, he⟩
  convert e.bijective using 1
  ext ⟨x⟩
  rfl

/-- The sphere is triangulated by two tetrahedra with the same boundary. -/
theorem exists_triangulation_sphere :
    ∃ (g : TetrahedralGluing Bool) (φ : Bool → C(stdSimplex ℝ (Fin 4), DoubleSphere.Carrier))
      (h : ∀ x y, g.Glued x y → φ x.1 x.2 = φ y.1 y.2),
      Function.Bijective (glueMaps g φ h) ∧ ∀ s, g.partner s = (!s.1, s.2) ∧ g.vertexMap s = 1 := by
  obtain ⟨φ, h, hb, -⟩ := exists_triangulation DoubleSphere.triangulation fun _ _ => id
  refine ⟨_, φ, h, hb, fun s => ?_⟩
  obtain ⟨⟨f, _ | _⟩, rfl⟩ := DoubleSphere.triangulation.side.surjective s
  · exact ⟨DoubleSphere.triangulation.neighbourSide_side_false f,
      DoubleSphere.triangulation.gluingPerm_side_false f⟩
  · exact ⟨DoubleSphere.triangulation.neighbourSide_side_true f,
      DoubleSphere.triangulation.gluingPerm_side_true f⟩

/-- Constant maps of the tetrahedra respect the gluing but triangulate nothing. -/
theorem not_bijective_const [Nonempty τ] (g : TetrahedralGluing τ) (m : M) :
    ¬Function.Bijective (glueMaps g (fun _ => ContinuousMap.const _ m) fun _ _ _ => rfl) := by
  intro hb
  let f : g.space → ℝ := Quot.lift (fun x => ∏ i, x.2 i) <| by
    rintro x y ⟨a, ha, -, hc⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ a) ha, Finset.prod_eq_zero (Finset.mem_univ _)
      ((hc a).trans ha)]
  obtain ⟨t⟩ := ‹Nonempty τ›
  have h : ∏ _ : Fin 4, (1 / 4 : ℝ) = ∏ i, (Pi.single 0 1 : Fin 4 → ℝ) i :=
    congrArg f (hb.1 (a₁ := .mk _ ⟨t, fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩)
      (a₂ := .mk _ ⟨t, Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩) rfl)
  simp [Fin.prod_univ_succ] at h

end Published2.FacePairing.TriangulationSanity

end
