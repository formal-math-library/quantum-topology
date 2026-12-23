import Canon.Topology.Knot.Khovanov.Deformation

noncomputable section

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  ClosedOrientedManifold
open scoped TensorProduct

universe u

namespace Khovanov.DeformationSanity

variable {C : OrientedBordismCategory.{u} 1} {S : DisjointUnionMonoidal C}

/-- In `F_c` the sphere `S^0_1 ∘ S^1_0` evaluates to `η_c(ε_c(1)) = η_c(v₊) = -c`.
Catalogue: qt-con-khovanov-s-c-deformed-functor-fc. -/
theorem universalDeformedTQFT_sphere (Z : UniversalDeformedTQFT S)
    (e : Cobordism (𝟙_ S.Cob) Z.circle) (k : Cobordism Z.circle (𝟙_ S.Cob))
    (he : e.IsElementary 0 1) (hk : k.IsElementary 1 0) :
    (ε Z.toFunctor ≫ Z.toFunctor.map e.toClass ≫ Z.toFunctor.map k.toClass ≫
      η Z.toFunctor).hom (1 : GroundRing) = -GroundRing.c := by
  have h := Z.map_counit k hk ((ε Z.toFunctor ≫ Z.toFunctor.map e.toClass).hom 1)
  rw [Z.map_unit e he] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
  rw [← h]
  simp [deformedCounit, counit]

/-- In `F_c`, birth then split gives `Δ_c(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊ + c v₋ ⊗ v₋`.
Catalogue: qt-con-khovanov-s-c-deformed-functor-fc. -/
theorem universalDeformedTQFT_birth_split (Z : UniversalDeformedTQFT S)
    (e : Cobordism (𝟙_ S.Cob) Z.circle) (d : Cobordism Z.circle (Z.circle ⊗ Z.circle : S.Cob))
    (he : e.IsElementary 0 1) (hd : d.IsElementary 1 2) :
    TensorProduct.map Z.circleEquiv.toLinearMap Z.circleEquiv.toLinearMap
      ((ε Z.toFunctor ≫ Z.toFunctor.map e.toClass ≫ Z.toFunctor.map d.toClass ≫
        δ Z.toFunctor Z.circle Z.circle).hom (1 : GroundRing)) =
      1 ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 +
        GroundRing.c • (DualNumber.eps ⊗ₜ[GroundRing] DualNumber.eps) := by
  have h := Z.map_comul d hd ((ε Z.toFunctor ≫ Z.toFunctor.map e.toClass).hom 1)
  rw [Z.map_unit e he] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
  rw [h]
  simp [deformedComul, comul]

/-- At `c = 0` the deformed TQFT is the TQFT of Khovanov's undeformed `(A, Δ, ε)`.
Catalogue: qt-con-khovanov-s-c-deformed-functor-fc. -/
theorem deformedTQFT_zero (R : Type) [CommRing R] :
    DeformedTQFT R 0 S = FrobeniusTQFT R (DualNumber R) (comul R) (counit R) S := by
  have h₁ : deformedComul R 0 = comul R := by ext x; simp [deformedComul]
  have h₂ : deformedCounit R 0 = counit R := by ext x; simp [deformedCounit]
  rw [DeformedTQFT, h₁, h₂]

end Khovanov.DeformationSanity

namespace Khovanov.PlaneDiagram.CubeOfResolutions.DeformationSanity

variable {D : PlaneDiagram} (Q : D.CubeOfResolutions) (j : ℤ)

/-- In filtration `k ≤ 0` the `c`-adic filtration is the whole weight-`j` part `C̄^s_j(D)`.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
theorem cFiltration_of_nonpos (k s : ℤ) (hk : k ≤ 0) :
    Q.cFiltration j k s = Q.shiftedGrading s j := by
  refine le_antisymm inf_le_left fun x hx => Submodule.mem_inf.2 ⟨hx, ?_⟩
  refine (Submodule.restrictScalars_mem ℤ _ x).2 (LinearMap.mem_range.2 ⟨x, ?_⟩)
  simp [Int.toNat_of_nonpos hk]

/-- The `c`-adic filtration is decreasing: `F_{k+1} ⊆ F_k`.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
theorem cFiltration_antitone (k s : ℤ) : Q.cFiltration j (k + 1) s ≤ Q.cFiltration j k s := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 ((Submodule.restrictScalars_mem ℤ _ _).1 h₂)
  refine Submodule.mem_inf.2 ⟨h₁, (Submodule.restrictScalars_mem ℤ _ _).2
    (LinearMap.mem_range.2 ⟨GroundRing.c ^ ((k + 1).toNat - k.toNat) • y, ?_⟩)⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
  rw [pow_mul_pow_sub _ (Int.toNat_le_toNat (by omega))]

/-- `B_r^{p,s} ⊆ Z_r^{p,s}`: the page `Z_r / B_r` is a genuine subquotient.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
theorem deformationBoundaries_le_cycles (r p s : ℤ) :
    Q.deformationBoundaries j r p s ≤ Q.deformationCycles j r p s := by
  refine sup_le (fun x hx => ?_) (fun y hy => ?_)
  · obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_inf.2 ⟨cFiltration_antitone Q j p s h₁, ?_⟩
    rwa [show p + r = p + 1 + (r - 1) by ring]
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    obtain ⟨-, h₂⟩ := Submodule.mem_inf.1 hx
    have h₃ := (Submodule.mem_iInf _).1 h₂ s
    rw [show p - r + 1 + (r - 1) = p by ring] at h₃
    refine Submodule.mem_inf.2 ⟨h₃, (Submodule.mem_iInf _).2 fun t => ?_⟩
    have h₀ : (Q.shiftedCubeComplex.d s t).hom ((Q.shiftedCubeComplex.d (s - 1) s).hom x) = 0 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d,
        ModuleCat.hom_zero, LinearMap.zero_apply]
    change (Q.shiftedCubeComplex.d s t).hom ((Q.shiftedCubeComplex.d (s - 1) s).hom x) ∈
      Q.cFiltration j (p + r) t
    rw [h₀]
    exact zero_mem _

/-- In negative filtration every page vanishes: `E_r^{p,q} = 0` for `p < 0`.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
theorem deformationPage_subsingleton (r p s : ℤ) (hp : p < 0) :
    Subsingleton (Q.deformationPage j r p s) := by
  have hle : Q.deformationCycles j r p s ≤ Q.deformationBoundaries j r p s := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨?_, ?_⟩)
    · rw [cFiltration_of_nonpos Q j (p + 1) s (by omega)]
      exact (Submodule.mem_inf.1 h₁).1
    · rwa [show p + 1 + (r - 1) = p + r by ring]
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | _ x => ?_
  induction b using Submodule.Quotient.induction_on with | _ y => ?_
  exact (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 (hle (Submodule.sub_mem _ x.2 y.2)))

end Khovanov.PlaneDiagram.CubeOfResolutions.DeformationSanity

