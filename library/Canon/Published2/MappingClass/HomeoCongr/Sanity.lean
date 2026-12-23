/-
Tests for the isomorphism of mapping class groups induced by a homeomorphism.
-/
import Canon.Published2.MappingClass.Congr
import Canon.Published2.MappingClass.HomeoCongr
import Canon.Surface.ToHomeoMod

/-!
# Tests for the isomorphism of mapping class groups induced by a homeomorphism

* The class of `f` goes to the class of `h ∘ f ∘ h⁻¹`, the identity induces the identity, and
  composites induce composites.
* For a diffeomorphism it extends the isomorphism of the smooth mapping class groups.
* For three points, whose mapping class group is the group of their permutations, a permutation `σ`
  induces `τ ↦ σ τ σ⁻¹`.
-/

noncomputable section

namespace Published2.MappingClass.HomeoCongrSanity

open Surface
open scoped Manifold ContDiff

section General

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace S']
  [ChartedSpace H' S'] [TopologicalSpace S''] [ChartedSpace H'' S'']

section Continuous

variable [IsManifold I 1 S] [IsManifold I' 1 S'] [IsManifold I'' 1 S'']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
  {o'' : Manifold.Orientation I'' S''} {P : Set S} {P' : Set S'} {P'' : Set S''}

/-- If `g ∘ h = h ∘ f`, the class of `f` goes to the class of `g`. -/
theorem homeoCongr_mk (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h) (hP : h '' P = P')
    (f : homeoGroup o P) (g : homeoGroup o' P')
    (hfg : ∀ x, (g : S' ≃ₜ S') (h x) = h ((f : S ≃ₜ S) x)) :
    homeoCongr h ho hP (HomeoMod.mk f) = HomeoMod.mk g := by
  refine congrArg HomeoMod.mk (Subtype.ext (Homeomorph.ext fun x => ?_))
  change h ((f : S ≃ₜ S) (h.symm x)) = _
  rw [← hfg, h.apply_symm_apply]

/-- The identity induces the identity. -/
theorem homeoCongr_refl (φ : HomeoMod o P) :
    homeoCongr (Homeomorph.refl S) (Manifold.Orientation.homeomorphPreserves_id o) (Set.image_id P)
      φ = φ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact homeoCongr_mk _ _ _ f f fun _ => rfl

/-- Composites induce composites. -/
theorem homeoCongr_trans (h : S ≃ₜ S') (ho : o.HomeomorphPreserves o' h) (hP : h '' P = P')
    (k : S' ≃ₜ S'') (ko : o'.HomeomorphPreserves o'' k) (kP : k '' P' = P'')
    (hk : o.HomeomorphPreserves o'' (h.trans k)) (hkP : h.trans k '' P = P'') (φ : HomeoMod o P) :
    homeoCongr (h.trans k) hk hkP φ = homeoCongr k ko kP (homeoCongr h ho hP φ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine congrArg HomeoMod.mk (Subtype.ext (Homeomorph.ext fun x => ?_))
  rfl

end Continuous

section Smooth

variable [IsManifold I ∞ S] [IsManifold I' ∞ S'] {o : Manifold.Orientation I S}
  {o' : Manifold.Orientation I' S'} {P : Set S} {P' : Set S'}

/-- For a diffeomorphism the isomorphism extends that of the smooth mapping class groups. -/
theorem homeoCongr_toHomeoMod (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) (hP : h '' P = P')
    (ho' : o.HomeomorphPreserves o' h.toHomeomorph) (φ : Surface.Mod o P) :
    homeoCongr h.toHomeomorph ho' hP (Mod.toHomeoMod o P φ) =
      Mod.toHomeoMod o' P' (congr h ho hP φ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rfl

end Smooth

end General

section Points

attribute [local instance] ChartedSpace.ofDiscreteTopology

local instance : IsManifold 𝓘(ℝ, PUnit) 1 (Fin 3) := .of_discreteTopology _

/-- Three points, each with the same sign. -/
def points (a : Orientation ℝ PUnit (Fin (Module.finrank ℝ PUnit))) :
    Manifold.Orientation 𝓘(ℝ, PUnit) (Fin 3) where
  toFun _ := a
  locally_const x₀ := by
    rw [nhds_discrete, Filter.eventually_pure]
    exact ⟨LinearEquiv.refl ℝ _, fun v => Subsingleton.elim (α := PUnit) _ _,
      DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := PUnit) _) a⟩

/-- The permutations of the three points preserve the orientation. -/
theorem homeomorphPreserves_points (a : Orientation ℝ PUnit (Fin (Module.finrank ℝ PUnit)))
    (f : Fin 3 ≃ₜ Fin 3) : (points a).HomeomorphPreserves (points a) f := by
  intro x _
  refine ⟨LinearEquiv.refl ℝ PUnit, {x}, fun _ => PUnit.unit, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans
      (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := PUnit) _) a)
  · rintro y rfl
    exact mem_extChartAt_source y
  · rintro y rfl
    exact mem_extChartAt_source (f y)
  · exact continuousOn_const
  · rintro y rfl
    exact ⟨Subsingleton.elim (α := PUnit) _ _, Subsingleton.elim (α := PUnit) _ _,
      fun t _ => iff_of_true (Subsingleton.elim (α := PUnit) _ _) rfl⟩

/-- A permutation of the three points as a mapping class. -/
def ofPerm (a : Orientation ℝ PUnit (Fin (Module.finrank ℝ PUnit))) (σ : Equiv.Perm (Fin 3)) :
    HomeoMod (points a) ∅ :=
  HomeoMod.mk ⟨σ.toHomeomorphOfDiscrete, homeomorphPreserves_points a _,
    fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim, Set.image_empty _⟩

/-- Different permutations of the points are different mapping classes, and a permutation `σ`
induces the conjugation `τ ↦ σ τ σ⁻¹`. -/
theorem homeoCongr_ofPerm (a : Orientation ℝ PUnit (Fin (Module.finrank ℝ PUnit))) :
    Function.Injective (ofPerm a) ∧ ∀ σ τ : Equiv.Perm (Fin 3),
      homeoCongr σ.toHomeomorphOfDiscrete (homeomorphPreserves_points a _) (Set.image_empty _)
        (ofPerm a τ) = ofPerm a (σ * τ * σ⁻¹) := by
  refine ⟨fun σ τ h => Equiv.ext fun x => ?_, fun σ τ => rfl⟩
  obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 h)
  have hF : F (0, x) = F (1, x) :=
    PreconnectedSpace.constant (Y := Fin 3) inferInstance (f := fun t : unitInterval => F (t, x))
      (by fun_prop)
  exact (h0 x).symm.trans (hF.trans (h1 x))

end Points

end Published2.MappingClass.HomeoCongrSanity

end
