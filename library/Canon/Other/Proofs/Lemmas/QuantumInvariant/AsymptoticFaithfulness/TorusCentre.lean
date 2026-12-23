import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.TraceRelations
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Global
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism

/-!
# The central mapping classes in genus one fix the characters

A closed surface of genus one is the torus, whose mapping classes contain both elementary shears.
A central class acts on the fundamental group by an automorphism commuting with both, so by the
identity or the inversion, and these fix every character.

## Main results

* `Canon.QuantumRep.isCharacterFixing_of_mem_center_genus_one`
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Canon.Skein.Torus (linearMap)

namespace Canon.QuantumRep

open CharacterVariety.CharacterRigidity

/-- An integral matrix of determinant one as a diffeomorphism of the torus. -/
def linearDiffeomorph (a b c d : ℤ) (h : a * d - b * c = 1) :
    Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus where
  toFun := linearMap a b c d
  invFun := linearMap d (-b) (-c) a
  left_inv z := by
    simp only [linearMap, mul_zpow, ← zpow_mul]
    ext1
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show a * d + c * -b = 1 by linarith,
        show b * d + d * -b = 0 by ring, zpow_one, zpow_zero, mul_one]
    · dsimp only
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show a * -c + c * a = 0 by ring,
        show b * -c + d * a = 1 by linarith, zpow_one, zpow_zero, one_mul]
  right_inv z := by
    simp only [linearMap, mul_zpow, ← zpow_mul]
    ext1
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show d * a + -c * b = 1 by linarith,
        show -b * a + a * b = 0 by ring, zpow_one, zpow_zero, mul_one]
    · dsimp only
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show d * c + -c * d = 0 by ring,
        show -b * c + a * d = 1 by linarith, zpow_one, zpow_zero, one_mul]
  contMDiff_toFun := Skein.Torus.contMDiff_linearMap
  contMDiff_invFun := Skein.Torus.contMDiff_linearMap

variable {S : ClosedOrientedManifold 2}

/-- A closed surface of genus one is the torus. -/
theorem exists_diffeomorph_torus (hg : IsSurfaceOfType 1 0 S.carrier) :
    ∃ d : S.carrier ≃ₘ⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Torus,
      IsOrientationPreserving S.orientation Skein.Torus.orientation d := by
  obtain ⟨e, he⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hg
  obtain ⟨f, hf⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (g := 1) (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  refine ⟨(e.trans f.symm).trans FlatTorus.torusDiffeomorph, ?_⟩
  have h₁ : IsOrientationPreserving S.orientation FlatTorus.orientedTorus.orientation
      (f.symm ∘ e) :=
    hf.symm_diffeomorph.comp he (f.symm.mdifferentiable (by simp)) (e.mdifferentiable (by simp))
  have h₂ : IsOrientationPreserving FlatTorus.orientedTorus.orientation Skein.Torus.orientation
      FlatTorus.torusDiffeomorph :=
    ManifoldOrientation.isOrientationPreserving_comap Skein.Torus.orientation
      FlatTorus.torusDiffeomorph (FlatTorus.torusDiffeomorph.contMDiff.of_le (by simp))
      FlatTorus.bijective_differential_torusDiffeomorph
  exact h₂.comp h₁ (FlatTorus.torusDiffeomorph.mdifferentiable (by simp))
    ((e.trans f.symm).mdifferentiable (by simp))

/-- The induced map at a fixed point is induced along the constant path. -/
private theorem equivOfPath_cast_map {F : Type*} [TopologicalSpace F] (f : C(F, F)) {x y : F}
    (h : f x = y) (a : FundamentalGroup F x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl)
      (FundamentalGroup.map f x a) = FundamentalGroup.mapOfEq f h a := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact equivOfPath_refl _

/-- A central mapping class of a surface of genus one fixes the characters. -/
theorem isCharacterFixing_of_mem_center_genus_one [ConnectedSpace S.carrier]
    (hg : IsSurfaceOfType 1 0 S.carrier)
    {h : MappingClassGroup S.orientation (∅ : Set S.carrier)}
    (hh : h ∈ Subgroup.center (MappingClassGroup S.orientation (∅ : Set S.carrier))) :
    IsCharacterFixing h := by
  obtain ⟨d, hd⟩ := exists_diffeomorph_torus hg
  obtain ⟨φ, rfl⟩ := MappingClassGroup.mk_surjective _ _ h
  set x : S.carrier := d.symm 1
  have hx : d x = 1 := d.apply_symm_apply 1
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  let D : FundamentalGroup S.carrier x →* FundamentalGroup Torus 1 :=
    FundamentalGroup.mapOfEq ⟨d, d.continuous⟩ hx
  let D' : FundamentalGroup Torus 1 →* FundamentalGroup S.carrier x :=
    FundamentalGroup.mapOfEq ⟨d.symm, d.symm.continuous⟩ rfl
  have hDD' : ∀ a, D (D' a) = a := fun a => by
    refine (mapOfEq_comp ⟨d, d.continuous⟩ ⟨d.symm, d.symm.continuous⟩ rfl hx
      (d.apply_symm_apply 1) a).trans ((mapOfEq_congr (g := ContinuousMap.id Torus)
        (ContinuousMap.ext d.apply_symm_apply) _ rfl a).trans ?_)
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact fundamentalGroup_map_id a
  have hD'D : ∀ a, D' (D a) = a := fun a => by
    refine (mapOfEq_comp ⟨d.symm, d.symm.continuous⟩ ⟨d, d.continuous⟩ hx rfl
      (d.symm_apply_apply x) a).trans ((mapOfEq_congr (g := ContinuousMap.id S.carrier)
        (ContinuousMap.ext d.symm_apply_apply) _ rfl a).trans ?_)
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact fundamentalGroup_map_id a
  have hcomm : ∀ a b : FundamentalGroup S.carrier x, a * b = b * a := fun a b => by
    rw [← hD'D (a * b), map_mul, mul_comm_torus, ← map_mul, hD'D]
  -- the shears, carried to the surface
  have hshear : ∀ (a b c e : ℤ) (hdet : a * e - b * c = 1),
      ∀ z, (D.comp θ).comp D' (FundamentalGroup.mapOfEq (torusMatrixMap a b c e)
          (torusMatrixMap_one ..) z) =
        FundamentalGroup.mapOfEq (torusMatrixMap a b c e) (torusMatrixMap_one ..)
          ((D.comp θ).comp D' z) := by
    intro a b c e hdet z
    let L := linearDiffeomorph a b c e hdet
    have hLd := (Skein.Torus.isOrientationPreserving_linearMap hdet).comp hd
      (L.mdifferentiable (by simp)) (d.mdifferentiable (by simp))
    obtain ⟨ψ, hψ⟩ : ∃ ψ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier),
        ∀ y, markedMap ψ y = d.symm (linearMap a b c e (d y)) :=
      ⟨⟨(d.toHomeomorph.trans L.toHomeomorph).trans d.toHomeomorph.symm,
        ⟨d.symm.contMDiff.comp (L.contMDiff.comp d.contMDiff),
          d.symm.contMDiff.comp (L.symm.contMDiff.comp d.contMDiff)⟩,
        hd.symm_diffeomorph.comp hLd (d.symm.mdifferentiable (by simp))
          ((L.contMDiff.comp d.contMDiff).mdifferentiable (by simp)), Set.image_empty _⟩,
        fun _ => rfl⟩
    have hψx : markedMap ψ x = x := by
      rw [hψ, hx]
      simp [linearMap, x]
    let η := FundamentalGroup.mapOfEq (markedMap ψ) hψx
    have hη : IsLoopInducedBy (markedMap ψ) η :=
      ⟨(Path.refl x).cast hψx rfl, fun w => (equivOfPath_cast_map _ hψx w).symm⟩
    have hc : MappingClassGroup.mk S.orientation ∅ (φ * ψ) =
        MappingClassGroup.mk S.orientation ∅ (ψ * φ) := by
      rw [map_mul, map_mul, Subgroup.mem_center_iff.1 hh]
    obtain ⟨v, hv⟩ := ((hθ.comp hη).of_homotopic (f := markedMap (ψ * φ))
      (homotopic_of_mk_eq hc.symm)).exists_conj (hη.comp hθ)
    have hηθ : ∀ w, η (θ w) = θ (η w) := fun w => by
      have := hv w
      rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, hcomm v, mul_inv_cancel_right] at this
    have hDη : ∀ w, D (η w) =
        FundamentalGroup.mapOfEq (torusMatrixMap a b c e) (torusMatrixMap_one ..) (D w) :=
      fun w => by
      refine (mapOfEq_comp _ _ hψx hx (by simp [hψx, hx]) w).trans (Eq.trans (mapOfEq_congr
        (ContinuousMap.ext fun y => ?_) _ _ w) (mapOfEq_comp _ _ hx (torusMatrixMap_one ..)
          (by simp [hx, torusMatrixMap_one]) w).symm)
      exact (congrArg d (hψ y)).trans (d.apply_symm_apply _)
    have h1 : D' (FundamentalGroup.mapOfEq (torusMatrixMap a b c e) (torusMatrixMap_one ..) z) =
        η (D' z) := by
      rw [← hD'D (η (D' z)), hDη, hDD']
    simp only [MonoidHom.comp_apply]
    rw [h1, ← hηθ, hDη]
  have hsurj : Function.Surjective ((D.comp θ).comp D') := fun a => by
    obtain ⟨b, hb⟩ := (bijective_of_isLoopInducedBy hθ).2 (D' a)
    exact ⟨D b, by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hD'D, hb, hDD']⟩
  refine isCharacterFixing_of_isLoopInducedBy hθ fun σ a => ?_
  rcases eq_self_or_eq_inv_of_commute_shears hsurj (hshear 1 0 1 1 (by norm_num))
      (hshear 1 1 0 1 (by norm_num)) with hi | hi
  all_goals
    have e := congrArg D' (hi (D a))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hD'D, hD'D] at e
  · rw [e]
  · rw [map_inv, hD'D] at e
    rw [e, map_inv]
    exact CharacterVariety.CharacterRigidity.sTr_inv _

end Canon.QuantumRep
