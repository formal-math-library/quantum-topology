/-
Tests for the empty skein.
-/
import Canon.Published2.EmptySkein
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Skein.PeripheralAction

/-!
# Tests for the empty skein

The empty skein generates the skein module of the 3-sphere, it is the identity of the skein algebra
of a surface, and embeddings of 3-manifolds preserve it.  In the solid torus it is neither zero nor
the class of the core.  For the 3-sphere and for knot complements it is the element that
`Canon.Skein.PeripheralAction` uses.
-/

noncomputable section

namespace Published2.EmptySkeinTests

open Set Skein
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M']

/-- The skein module of the 3-sphere is free on the empty skein. -/
theorem exists_linearEquiv_sphere (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : SkeinModule (Manifold.sphereOrientation 3) R A ≃ₗ[R] R,
      e (emptySkein (Manifold.sphereOrientation 3) R A) = 1 := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  exact ⟨e, he⟩

/-- The empty skein is the identity of the skein algebra of a surface. -/
theorem emptySkein_eq_one [FiniteDimensional ℝ E] (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) :
    emptySkein (thickenedOrientation o) R A = (1 : SkeinAlgebra o R A) :=
  rfl

/-- An embedding that preserves orientation sends the empty skein to the empty skein. -/
theorem map_emptySkein {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    (R : Type*) [CommRing R] (A : Rˣ) {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves o' j) :
    SkeinModule.map o o' R A j (emptySkein o R A) = emptySkein o' R A :=
  SkeinModule.map_mk_of_coe_eq hj hinj ho (by simp)

/-- A trivial framed knot is `-(A² + A⁻²)` times the empty skein. -/
theorem mk_unknot {o : Manifold.Orientation I M} (R : Type*) [CommRing R] (A : Rˣ)
    {L : FramedLink I M} (hL : IsTrivialUnion o ∅ L) :
    SkeinModule.mk o R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • emptySkein o R A) :=
  SkeinModule.mk_trivialUnion o R A hL

/-- In the solid torus, the handlebody of genus one, the empty skein is not zero and is not a
multiple of the class of the core. -/
theorem emptySkein_solidTorus (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    emptySkein (thickenedOrientation annulusOrientation) R A ≠ 0 ∧
      ∀ c : R, emptySkein (thickenedOrientation annulusOrientation) R A ≠
        c • curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) := by
  obtain ⟨b, hb⟩ := exists_basis_annulus_core_pow R A
  have h0 : emptySkein (thickenedOrientation annulusOrientation) R A = b 0 := by
    rw [hb, pow_zero]
    rfl
  have h1 : curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) = b 1 := by
    rw [hb, pow_one]
  refine ⟨fun h => b.ne_zero 0 (h0.symm.trans h), fun c h => ?_⟩
  rw [h0, h1] at h
  have := congrArg (fun x => b.repr x 0) h
  simp at this

/-- For the 3-sphere the empty skein is `Skein.SphereSkeinModule.empty`. -/
theorem emptySkein_sphere (R : Type*) [CommRing R] (A : Rˣ) :
    emptySkein (Manifold.sphereOrientation 3) R A = SphereSkeinModule.empty R A :=
  rfl

/-- For the complement of a knot the empty skein is `Skein.KnotSkeinModule.empty`. -/
theorem emptySkein_complement
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (R : Type*)
    [CommRing R] (A : Rˣ) :
    emptySkein ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A =
      KnotSkeinModule.empty K R A :=
  rfl

end Published2.EmptySkeinTests

end
