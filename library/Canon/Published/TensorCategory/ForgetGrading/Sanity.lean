import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.Published.TensorCategory.ForgetGrading

/-!
# Tests for the forgetful functor from graded vector spaces

The forgetful functor `Vec_G^ω ⥤ Vec` is linear and faithful, over a field it is exact, and the
dimension of the underlying space is the number of homogeneous basis vectors. It forgets the
degrees: the lines `δ_g` all have the same underlying line, so that the functor is not full for a
non-trivial group.
-/

noncomputable section

universe u v

open CategoryTheory TensorCat groupCohomology

namespace Published.TensorCategory.ForgetGradingSanity

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The linear map of a morphism `f` sends the basis vector `i` to the row `i` of the matrix
of `f`. -/
theorem map_single {X Y : VecG k ω} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    ((forgetGrading k ω).map f).hom.hom (Pi.single i 1 : X.ι → k) j = VecG.mat f i j := by
  change Matrix.vecMul (Pi.single i 1) (VecG.mat f) j = _
  rw [Matrix.single_one_vecMul]
  rfl

/-- The dimension of the underlying space is the number of homogeneous basis vectors. -/
theorem finrank_obj [Nontrivial k] (X : VecG k ω) :
    Module.finrank k ((forgetGrading k ω).obj X) = Fintype.card X.ι :=
  Module.finrank_fintype_fun_eq_card k

/-- The forgetful functor is faithful. -/
theorem faithful : (forgetGrading k ω).Faithful where
  map_injective h := VecG.hom_ext fun i j => by
    rw [← map_single, ← map_single, h]

/-- The forgetful functor is additive. -/
theorem additive : (forgetGrading k ω).Additive where
  map_add {_ _} f g := FGModuleCat.hom_ext <| LinearMap.ext fun x =>
    Matrix.vecMul_add (VecG.mat f) (VecG.mat g) x

/-- The forgetful functor is `k`-linear. -/
theorem linear : (forgetGrading k ω).Linear k where
  map_smul {_ _} f c := FGModuleCat.hom_ext <| LinearMap.ext fun x =>
    Matrix.vecMul_smul x c (VecG.mat f)

/-- Over a field the forgetful functor preserves finite limits. -/
theorem preservesFiniteLimits {k : Type u} [Field k] (ω : mulCocycles₃ G kˣ) :
    Limits.PreservesFiniteLimits (forgetGrading k ω) :=
  have := (VecG.isTensor (k := k) (ω := ω)).toIsMultitensor.toIsLocallyFinite
  have := VecG.isSemisimple ω
  have := additive (ω := ω)
  preservesFiniteLimits_of_isSemisimple k (forgetGrading k ω)

/-- Over a field the forgetful functor preserves finite colimits. -/
theorem preservesFiniteColimits {k : Type u} [Field k] (ω : mulCocycles₃ G kˣ) :
    Limits.PreservesFiniteColimits (forgetGrading k ω) :=
  have := (VecG.isTensor (k := k) (ω := ω)).toIsMultitensor.toIsLocallyFinite
  have := VecG.isSemisimple ω
  have := additive (ω := ω)
  preservesFiniteColimits_of_isSemisimple k (forgetGrading k ω)

/-- The lines `δ_g` and `δ_h` have the same underlying vector space. -/
theorem obj_single_eq (g h : G) : (forgetGrading k ω).obj (VecG.single k ω g) =
    (forgetGrading k ω).obj (VecG.single k ω h) := rfl

/-- The forgetful functor is not full when `G` is not trivial: for `g ≠ h` no morphism from `δ_g` to
`δ_h` gives the identity of the underlying line. -/
theorem not_full [Nontrivial k] [Nontrivial G] : ¬ (forgetGrading k ω).Full := by
  intro hF
  obtain ⟨g, h, hgh⟩ := exists_pair_ne G
  obtain ⟨f, hf⟩ := (forgetGrading k ω).map_surjective (X := VecG.single k ω g)
    (Y := VecG.single k ω h) (𝟙 ((forgetGrading k ω).obj (VecG.single k ω g)))
  have h1 := map_single f PUnit.unit PUnit.unit
  rw [hf, VecG.mat_eq_zero f hgh] at h1
  change (Pi.single PUnit.unit 1 : PUnit.{1} → k) PUnit.unit = 0 at h1
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

end Published.TensorCategory.ForgetGradingSanity

end
