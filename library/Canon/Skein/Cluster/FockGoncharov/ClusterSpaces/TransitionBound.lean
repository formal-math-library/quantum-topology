import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.TransitionDomain

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.PositiveSpace

open MonomialGluing

variable {X : PositiveSpace.{0}} {α₀ : X.G}

/-- On an admissible open `U` of the transition from the chart `d` to the chart `c`, a regular
function `g` of `H_d` that the transition makes the pullback of a unit `u` of `H_c` (on function
fields) restricts to a unit: it is the pullback of `u` by the open immersion of `U`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the variety is glued from tori along the birational transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem isUnit_appTop_of_isAdmissibleOpen (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) (hU : IsAdmissibleOpen c d U)
    (u : Γ(torusScheme ℤ (X.ψ.obj c.1).Λ, ⊤)) (hu : IsUnit u)
    (g : Γ(torusScheme ℤ (X.ψ.obj d.1).Λ, ⊤))
    (hg : (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (latticeTorus.functionFieldEquiv _
          ((torusScheme ℤ (X.ψ.obj c.1).Λ).germToFunctionField ⊤ u))) =
      (torusScheme ℤ (X.ψ.obj d.1).Λ).germToFunctionField ⊤ g) :
    IsUnit (U.ι.appTop g) := by
  obtain ⟨hne, φ, hφi, hφ⟩ := hU
  have : Nonempty U.toScheme := let ⟨x⟩ := hne; ⟨x⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have key : φ.appTop u = U.ι.appTop g := by
    apply U.toScheme.germToFunctionField_injective ⊤
    rw [appTop_germ, appTop_germ, hφ, hg]
  rw [← key]
  exact hu.map φ.appTop.hom

/-- Every admissible open of the transition from `d` to `c` lies in the basic open `D(g)` of a
regular function `g` of `H_d` that the transition makes the pullback of a unit of `H_c`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem le_basicOpen_of_isAdmissibleOpen (c d : Σ α : X.G, α ⟶ α₀)
    (U : (torusScheme ℤ (X.ψ.obj d.1).Λ).Opens) (hU : IsAdmissibleOpen c d U)
    (u : Γ(torusScheme ℤ (X.ψ.obj c.1).Λ, ⊤)) (hu : IsUnit u)
    (g : Γ(torusScheme ℤ (X.ψ.obj d.1).Λ, ⊤))
    (hg : (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (latticeTorus.functionFieldEquiv _
          ((torusScheme ℤ (X.ψ.obj c.1).Λ).germToFunctionField ⊤ u))) =
      (torusScheme ℤ (X.ψ.obj d.1).Λ).germToFunctionField ⊤ g) :
    U ≤ (torusScheme ℤ (X.ψ.obj d.1).Λ).basicOpen g := by
  have hpre : U.ι ⁻¹ᵁ (torusScheme ℤ (X.ψ.obj d.1).Λ).basicOpen g = ⊤ := by
    rw [Scheme.preimage_basicOpen_top]
    exact Scheme.basicOpen_of_isUnit _ (isUnit_appTop_of_isAdmissibleOpen c d U hU u hu g hg)
  intro x hx
  have hmem : (⟨x, hx⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ (torusScheme ℤ (X.ψ.obj d.1).Λ).basicOpen g := by
    rw [hpre]
    trivial
  exact hmem

/-- The open `transitionDomain c d` along which the transition glues `H_d` to `H_c` lies in the
basic open `D(g)` of every regular function `g` of `H_d` that the transition makes the pullback of
a unit of `H_c`: the transition glues at most where `g` is a unit.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the variety is glued from tori along the birational transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionDomain_le_basicOpen (c d : Σ α : X.G, α ⟶ α₀)
    (u : Γ(torusScheme ℤ (X.ψ.obj c.1).Λ, ⊤)) (hu : IsUnit u)
    (g : Γ(torusScheme ℤ (X.ψ.obj d.1).Λ, ⊤))
    (hg : (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (latticeTorus.functionFieldEquiv _
          ((torusScheme ℤ (X.ψ.obj c.1).Λ).germToFunctionField ⊤ u))) =
      (torusScheme ℤ (X.ψ.obj d.1).Λ).germToFunctionField ⊤ g) :
    transitionDomain c d ≤ (torusScheme ℤ (X.ψ.obj d.1).Λ).basicOpen g :=
  sSup_le fun U hU => le_basicOpen_of_isAdmissibleOpen c d U hU u hu g hg

/-- A character `X^v` of a torus is a unit of its ring of Laurent polynomials.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem isUnit_single_one {Λ : Type} [AddCommGroup Λ] (v : Λ) :
    IsUnit (AddMonoidAlgebra.single v (1 : ℤ)) :=
  ⟨⟨AddMonoidAlgebra.single v 1, AddMonoidAlgebra.single (-v) 1,
    by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl,
    by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl⟩, rfl⟩

/-- If the transition from `d` to `c` pulls a character `X^v` of `H_c` back to a Laurent
polynomial `r` with integer coefficients (read in `ℚ(H_d)`), then `transitionDomain c d` lies in
the basic open `D(r)` of `H_d = Spec ℤ[Λ_d]`: the transition glues at most where `r` is a unit.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the variety is glued from tori along the birational transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem transitionDomain_le_basicOpen_single (c d : Σ α : X.G, α ⟶ α₀)
    (v : (X.ψ.obj c.1).Λ) (r : AddMonoidAlgebra ℤ (X.ψ.obj d.1).Λ)
    (hr : (X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback
        (algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj c.1).Λ) _ (AddMonoidAlgebra.single v 1)) =
      algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj d.1).Λ) _
        (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) r)) :
    transitionDomain c d ≤ (torusScheme ℤ (X.ψ.obj d.1).Λ).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ (X.ψ.obj d.1).Λ))).inv r) := by
  refine transitionDomain_le_basicOpen c d
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ))).inv
      (AddMonoidAlgebra.single v 1))
    ((isUnit_single_one v).map (Scheme.ΓSpecIso _).inv.hom) _ ?_
  rw [← algebraMap_eq_germ, ← algebraMap_eq_germ, functionFieldEquiv_algebraMap,
    AddMonoidAlgebra.mapRingHom_single, map_one, hr, ← functionFieldEquiv_algebraMap,
    RingEquiv.symm_apply_apply]

end AlgebraicGeometry.PositiveSpace
