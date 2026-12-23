import Canon.Skein.Cluster.FockGoncharov.Torus


noncomputable section

namespace TorusFurtherChecks2

open CategoryTheory AlgebraicGeometry

universe u

def dualEquivAddMonoidHom (Λ : Type u) [AddCommGroup Λ] : Module.Dual ℤ Λ ≃+ (Λ →+ ℤ) :=
  (addMonoidHomLequivInt (A := Λ) (B := ℤ) ℤ).symm.toAddEquiv

theorem moduleDual_int_addEquiv_addMonoidHom (Λ : Type u) [AddCommGroup Λ] :
    ∃ e : Module.Dual ℤ Λ ≃+ (Λ →+ ℤ),
      (∀ a : Module.Dual ℤ Λ, e a = a.toAddMonoidHom) ∧
      (∀ f : Λ →+ ℤ, e.symm f = f.toIntLinearMap) ∧
      (∀ (a : Module.Dual ℤ Λ) (v : Λ), e a v = a v) :=
  ⟨dualEquivAddMonoidHom Λ, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem cocharacter_dualEquivAddMonoidHom_symm (R : Type u) [CommRing R] {Λ : Type u}
    [AddCommGroup Λ] (f : Λ →+ ℤ) :
    latticeTorus.cocharacter R ((dualEquivAddMonoidHom Λ).symm f) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R f)) :=
  rfl

theorem dualEquivAddMonoidHom_symm_fin_two :
    (dualEquivAddMonoidHom (Fin 2 →₀ ℤ)).symm (Finsupp.applyAddHom 0) =
        Finsupp.lapply (R := ℤ) 0 ∧
      (dualEquivAddMonoidHom (Fin 2 →₀ ℤ)).symm (Finsupp.applyAddHom 0)
        (Finsupp.single 0 3 + Finsupp.single 1 (-5)) = 3 := by
  refine ⟨LinearMap.ext fun _ => rfl, ?_⟩
  change (Finsupp.single 0 3 + Finsupp.single 1 (-5) : Fin 2 →₀ ℤ) 0 = 3
  simp

end TorusFurtherChecks2
