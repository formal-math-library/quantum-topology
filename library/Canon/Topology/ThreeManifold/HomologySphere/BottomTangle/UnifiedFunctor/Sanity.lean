/-
Tests for Habiro's functor on bottom tangles in homology handlebodies.
-/
import Canon.FiniteTypeFoundations.Cobordism.Category
import Canon.FiniteTypeFoundations.Cobordism.Composition.Sanity
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.CapLagrangian
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Capping
import Canon.Topology.ThreeManifold.HomologySphere.BottomTangle.UnifiedFunctor
import Canon.WRT.UnifiedSurgery.Sanity

/-!
# Tests for Habiro's functor

The category of bottom tangles in homology handlebodies is that of Lagrangian cobordisms.  Habiro's
functor gives back the unified invariant of every integral homology sphere, and so it is not
constant.
-/

noncomputable section

namespace ComplementaryLemmas.HomologyBottomTangleCat

open CategoryTheory MonoidalCategory FiniteTypeFoundations Opposite
open scoped Manifold ContDiff

universe v u

/-! ### The category -/

/-- Lagrangian cobordisms as bottom tangles. -/
def ofLCob : LCob ⥤ HomologyBottomTangleCat where
  obj a := of a
  map a := Quiver.Hom.op ⟨a.1, a.2⟩

/-- **The category is that of Lagrangian cobordisms.** -/
instance : ofLCob.IsEquivalence where
  faithful := ⟨fun {a b} _ _ h => Subtype.ext
    (congrArg (fun φ : of a ⟶ of b => φ.unop.hom) h)⟩
  full := ⟨fun {a b} (φ : of a ⟶ of b) => ⟨⟨φ.unop.hom, φ.unop.property⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.unop.obj, ⟨Iso.refl _⟩⟩⟩

variable {g h f k : ℕ}

/-- Every morphism comes from a Lagrangian cobordism. -/
theorem exists_homMk_eq (φ : of g ⟶ of f) : ∃ (M : Cobordism g f) (hM : M.IsLagrangian),
    homMk M hM = φ := by
  obtain ⟨⟨c, M, rfl, hM⟩⟩ := φ
  exact ⟨M, hM, rfl⟩

/-- Cobordisms are composed by gluing, the first on top. -/
theorem homMk_comp_homMk {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hM : M.IsLagrangian) (hN : N.IsLagrangian) (hP : Cobordism.IsComposite M N P) :
    homMk M hM ≫ homMk N hN = homMk P (hM.of_isComposite hP hN) :=
  Quiver.Hom.unop_inj (WideSubcategory.hom_ext _ (CobordismClass.comp_mk hP))

/-- Their tensor product is the boundary connected sum. -/
theorem homMk_tensorHom_homMk {M : Cobordism g f} {N : Cobordism h k}
    {P : Cobordism (g + h) (f + k)} (hM : M.IsLagrangian) (hN : N.IsLagrangian)
    (hP : P.IsLagrangian) (h : M.IsTensor N P) :
    (homMk M hM ⊗ₘ homMk N hN) = homMk P hP :=
  Quiver.Hom.unop_inj (WideSubcategory.hom_ext _ (CobordismClass.tensor_mk h))

/-- Not every cobordism is the exterior of a bottom tangle in a homology handlebody. -/
theorem exists_forall_hom_ne (i : Fin g) :
    ∃ c : CobordismClass g g, ∀ φ : of g ⟶ of g, φ.unop.hom ≠ c := by
  obtain ⟨c, hc⟩ := (CompositionSanity.lagrangian_examples i).2
  exact ⟨c, fun φ => hc ⟨φ.unop.hom, φ.unop.property⟩⟩

/-! ### The functor -/

/-- An integral homology sphere without an open ball is a Lagrangian cobordism, which it caps. -/
theorem exists_isCappedBy {N : BordismB.ClosedOrientedManifold 3}
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) :
    ∃ M : Cobordism 0 0, M.IsLagrangian ∧ M.IsCappedBy N := by
  obtain ⟨-, -, -, -, _, -⟩ := id hN
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  obtain ⟨i, hi, -⟩ := FurtherTheorems.HomologySphereFiltration.exists_isReversedBall N.orientation
    isOpen_univ Set.univ_nonempty
  exact ⟨hi.puncture, FurtherTheorems.FiniteTypeHomologySphere.isLagrangian_of_isCappedBy
    hi.isCappedBy_puncture hN, hi.isCappedBy_puncture⟩

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear HabiroRingB D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear HabiroRingB D] [BraidedCategory D]

/-- Different elements of the Habiro ring act differently on the image of the unit. -/
theorem smul_id_injective (F : SurfaceCobordismCategory.UnifiedFunctor D) :
    Function.Injective fun r : HabiroRingB => r • 𝟙 (F.obj (of 0)) := fun r s h => by
  have e (r : HabiroRingB) : Functor.LaxMonoidal.ε F.toFunctor ≫
      (r • 𝟙 (F.obj (𝟙_ HomologyBottomTangleCat))) ≫ Functor.OplaxMonoidal.η F.toFunctor =
        r • 𝟙 (𝟙_ D) := by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η]
  exact F.bijective_smul_id.1 ((e r).symm.trans ((congrArg (fun φ =>
    Functor.LaxMonoidal.ε F.toFunctor ≫ φ ≫ Functor.OplaxMonoidal.η F.toFunctor) h).trans (e s)))

/-- **The functor gives back the unified invariant**: a homology ball is sent to the multiplication
by one element of the Habiro ring, which is the invariant of the sphere that caps the ball. -/
theorem map_homMk_eq_iff (F : SurfaceCobordismCategory.UnifiedFunctor D) {M : Cobordism 0 0}
    (hM : M.IsLagrangian) {N : BordismB.ClosedOrientedManifold 3} (hN : M.IsCappedBy N)
    {J : HabiroRingB} (hJ : WRT.IsUnifiedSurgeryValue N.carrier N.orientation J) (r : HabiroRingB) :
    F.map (homMk M hM) = r • 𝟙 (F.obj (of 0)) ↔ r = J := by
  rw [F.map_homMk hM hN hJ]
  exact ⟨fun h => (smul_id_injective F h).symm, fun h => h ▸ rfl⟩

/-- **The functor is not constant**: it sends the punctured Poincaré sphere to the multiplication by
the series of this sphere, which is not the identity. -/
theorem exists_map_eq_poincareSeries (F : SurfaceCobordismCategory.UnifiedFunctor D) :
    ∃ φ : of 0 ⟶ of 0, F.map φ = WRT.poincareSeries • 𝟙 _ ∧ F.map φ ≠ 𝟙 _ := by
  obtain ⟨K, N, _, _, _, o, -, -, -, hJ, -, h1⟩ := WRT.exists_isUnifiedSurgeryValue_poincareSeries
  have : T2Space N := hJ.1.2.1
  have : CompactSpace N := hJ.1.2.2.1
  obtain ⟨M, hM, hN⟩ := exists_isCappedBy (N := { carrier := N, orientation := o }) hJ.1
  refine ⟨homMk M hM, F.map_homMk hM hN hJ, fun h => ?_⟩
  rw [← one_smul HabiroRingB (𝟙 (F.obj (of 0))), map_homMk_eq_iff F hM hN hJ] at h
  rw [← h] at h1
  simp at h1

/-- It is not the constant functor. -/
theorem exists_map_ne_id (F : SurfaceCobordismCategory.UnifiedFunctor D) :
    ∃ φ : of 0 ⟶ of 0, F.map φ ≠ 𝟙 _ :=
  (exists_map_eq_poincareSeries F).imp fun _ => And.right

end ComplementaryLemmas.HomologyBottomTangleCat

end
