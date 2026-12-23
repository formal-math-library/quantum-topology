import Canon.Other.Proofs.Lemmas.LinearAlgebra.CharpolyExact
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.CoefficientSequence
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Characteristic polynomials along the coefficient sequence

Over a field `F`, when `g` kills the twisted homology of degree `k + 1`, the polynomial of an
element `t` on the homology with coefficients in the quotient by `g` is the product of its
polynomials on degree `k + 1` and on the classes of degree `k` killed by `g`.
-/

noncomputable section

open Module

namespace Canon

/-- An endomorphism of a trivial space has characteristic polynomial `1`. -/
lemma charpoly_eq_one_of_subsingleton {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Subsingleton V] (f : V →ₗ[F] V) : f.charpoly = 1 := by
  have : Module.Finite F V := Module.Finite.of_finite
  refine f.charpoly_monic.natDegree_eq_zero.1 ?_
  rw [f.charpoly_natDegree]
  exact Module.finrank_zero_of_subsingleton

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X] {R R' : Type} [CommRing R] [CommRing R'] [IsDomain R]
  {F : Type} [Field F] [Algebra F R] [Algebra F R'] (θ : EdgeTwist X R) {φ : R →+* R'} {g : R}
  {A B : Set X} {k : ℕ}

/-- The polynomial of `t` over the quotient ring is the product of those on the next degree and on
the classes killed by `g`. -/
theorem finite_and_charpoly_changeRing (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {g}) (hg : g ≠ 0)
    (hφc : ∀ c, φ (algebraMap F R c) = algebraMap F R' c) (hBA : B ⊆ A) (t : R)
    [Module.Finite F (θ.PairHomology A B (k + 1))]
    [Module.Finite F (Submodule.torsionBy R (θ.PairHomology A B k) g)]
    (hA : ∀ z : θ.PairHomology A B (k + 1), g • z = 0) :
    ∃ h : Module.Finite F ((θ.mapRing φ).PairHomology A B (k + 1)),
      @LinearMap.charpoly F _ _ _ _ _ h
          (Algebra.lsmul F F ((θ.mapRing φ).PairHomology A B (k + 1)) (φ t)) =
        (Algebra.lsmul F F (θ.PairHomology A B (k + 1)) t).charpoly *
          (Algebra.lsmul F F (Submodule.torsionBy R (θ.PairHomology A B k) g) t).charpoly := by
  obtain ⟨hker₁, -⟩ := θ.exists_coefficient_connecting hφ hker hg hBA (k + 1)
  obtain ⟨-, δ, hδ, hδker, hδim⟩ := θ.exists_coefficient_connecting hφ hker hg hBA k
  let f : θ.PairHomology A B (k + 1) →ₗ[F] (θ.mapRing φ).PairHomology A B (k + 1) :=
    { toFun := θ.changeRing φ A B (k + 1)
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        rw [← algebraMap_smul R c z, map_smulₛₗ, hφc, algebraMap_smul, RingHom.id_apply] }
  let u : (θ.mapRing φ).PairHomology A B (k + 1) →ₗ[F]
      Submodule.torsionBy R (θ.PairHomology A B k) g :=
    { toFun := fun y ↦ ⟨δ y, (Submodule.mem_torsionBy_iff g _).2 ((hδim _).2 ⟨y, rfl⟩)⟩
      map_add' := fun y y' ↦ Subtype.ext (map_add δ y y')
      map_smul' := fun c y ↦ Subtype.ext (by
        show δ (c • y) = c • δ y
        rw [← algebraMap_smul R' c y, ← hφc, hδ, algebraMap_smul]) }
  have hfinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz ↦ by
    obtain ⟨w, rfl⟩ := (hker₁ z).1 hz
    exact hA w
  have hfu : Function.Exact f u := fun y ↦ by
    rw [Set.mem_range, ← Subtype.coe_inj]
    exact (hδker y).trans ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz⟩⟩
  have hu : Function.Surjective u := fun z ↦ by
    obtain ⟨y, hy⟩ := (hδim _).1 ((Submodule.mem_torsionBy_iff g _).1 z.2)
    exact ⟨y, Subtype.ext hy⟩
  have hfin : Module.Finite F ((θ.mapRing φ).PairHomology A B (k + 1)) :=
    Canon.finite_of_exact hfu inferInstance inferInstance
  refine ⟨hfin, ?_⟩
  have h := charpoly_mul_of_exact (φA := Algebra.lsmul F F _ t) (φB := Algebra.lsmul F F _ (φ t))
    (φC := Algebra.lsmul F F _ t) (φD := (0 : PUnit.{1} →ₗ[F] PUnit.{1}))
    (φE := (0 : PUnit.{1} →ₗ[F] PUnit.{1})) (f := f) (g := u) (u := 0) (v := LinearMap.id)
    (fun z ↦ ?_) (fun y ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl) hfinj hfu
    (fun z ↦ iff_of_true (Subsingleton.elim _ _) (hu z))
    (fun z ↦ iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩) (fun z ↦ ⟨z, rfl⟩)
  · simpa [charpoly_eq_one_of_subsingleton] using h.symm
  · show θ.changeRing φ A B (k + 1) (t • z) = φ t • θ.changeRing φ A B (k + 1) z
    exact map_smulₛₗ _ _ _
  · exact Subtype.ext (hδ t y)

end EdgeTwist

end Canon

end
