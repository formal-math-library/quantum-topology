import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.Lemmas.Links3.TensorCat.UnitaryCenter
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterOfRep
import Canon.Lemmas.TensorCat.UnitaryCentre
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.Published3.TensorCat.UnitaryCenter
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.UnitaryModule

/-!
# Tests for the unitary Drinfeld centre

* An object of the centre of the `G`-graded vector spaces that comes from a representation of `G` by
  matrices belongs to the unitary centre exactly when these matrices are unitary. So the unitary
  centre is smaller than the centre, but for a C*-fusion category it is equivalent to it.
* With the adjoints of its morphisms the unitary centre is a monoidal ∗-category whose braiding is
  unitary, and no other dagger is respected by the forgetful functor.
* The objects of a unitary braided fusion category, with their braidings, belong to the unitary
  centre.
-/

namespace Published3.UnitaryCenterSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory DrinfeldCenter groupCohomology

section VecG

variable {G : Type v} [Group G] (ω : mulCocycles₃ G ℂˣ) [VecG.IsUnitaryCocycle ω]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Property. A representation of `G` by matrices gives an object of the centre of the `G`-graded
vector spaces. It belongs to the unitary centre exactly when the matrices are unitary. -/
theorem unitaryCenter_rep_iff (N : G →* Matrix ι ι ℂ) :
    unitaryCenter (VecG ℂ ω)
        (DrinfeldCenter.mk (VecG.trivialDegObj ℂ ω ι) (VecG.repHalfBraiding N)) ↔
      ∀ g, N g ∈ Matrix.unitaryGroup ι ℂ := by
  have hN : ∀ g, N g ∈ Matrix.unitaryGroup ι ℂ ↔ (N g).conjTranspose = N g⁻¹ := by
    intro g
    have h : N g * N g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h' : N g⁻¹ * N g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    refine ⟨fun hs => ?_, fun hs => by rw [hs, h]⟩
    simpa [← mul_assoc, h'] using congrArg (N g⁻¹ * ·) hs
  have hω : ∀ g, star (((VecG.lineNorm ω g)⁻¹ : ℂˣ) : ℂ) = VecG.lineNorm ω g := by
    intro g
    have h1 : ‖(VecG.lineNorm ω g : ℂ)‖ = 1 := by
      rw [VecG.lineNorm, Units.val_mul, norm_mul, VecG.IsUnitaryCocycle.norm_eq_one,
        VecG.IsUnitaryCocycle.norm_eq_one, mul_one]
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj h1]
    exact star_star _
  have key : ∀ (U : VecG ℂ ω) (u w : U.ι) (i j : ι),
      VecG.mat (dagger (VecG.repExchangeIso N U).hom) (u, j) (i, w) =
          VecG.mat (VecG.repExchangeIso N U).inv (u, j) (i, w) ↔
        (u = w → (N (U.deg u)).conjTranspose j i = N (U.deg u)⁻¹ j i) := by
    intro U u w i j
    change star (if w = u then (((VecG.lineNorm ω (U.deg w))⁻¹ : ℂˣ) : ℂ) * N (U.deg w) i j
      else 0) = (if u = w then (VecG.lineNorm ω (U.deg u) : ℂ) * N (U.deg u)⁻¹ j i else 0) ↔ _
    by_cases h : u = w
    · subst h
      rw [if_pos rfl, if_pos rfl, star_mul', hω, mul_right_inj' (Units.ne_zero _)]
      exact ⟨fun h _ => h, fun h => h rfl⟩
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]
      exact ⟨fun _ h' => absurd h' h, fun _ => rfl⟩
  simp only [hN]
  constructor
  · intro h g
    ext j i
    exact (key (VecG.single ℂ ω g) PUnit.unit PUnit.unit i j).1 (congrFun (congrFun
      (congrArg VecG.mat (h (VecG.single ℂ ω g))) (PUnit.unit, j)) (i, PUnit.unit)) rfl
  · intro h U
    refine VecG.hom_ext fun p q => ?_
    exact (key U p.1 q.2 q.1 p.2).2 fun _ => by rw [h]

/-- Non-example. The group `ℤ/2` has a representation by matrices that are not unitary, so the
centre of the `ℤ/2`-graded vector spaces has an object outside of the unitary centre. -/
theorem exists_not_unitaryCenter :
    ∃ N : Multiplicative (ZMod 2) →* Matrix (Fin 2) (Fin 2) ℂ,
      ¬ unitaryCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (DrinfeldCenter.mk (VecG.trivialDegObj ℂ _ (Fin 2)) (VecG.repHalfBraiding N)) := by
  have : VecG.IsUnitaryCocycle (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :=
    ⟨fun _ _ _ => norm_one⟩
  have hA : !![(1 : ℂ), 1; 0, -1] * !![(1 : ℂ), 1; 0, -1] = 1 := by
    simp [Matrix.one_fin_two]
  let N : Multiplicative (ZMod 2) →* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun g => if g = 1 then 1 else !![1, 1; 0, -1]
      map_one' := if_pos rfl
      map_mul' := by
        have h2 : ∀ g h : Multiplicative (ZMod 2), g ≠ 1 → h ≠ 1 → g * h = 1 := by decide
        intro g h
        by_cases hg : g = 1
        · simp [hg]
        by_cases hh : h = 1
        · simp [hh]
        rw [if_pos (h2 g h hg hh), if_neg hg, if_neg hh, hA] }
  refine ⟨N, fun h => ?_⟩
  have h1 : !![(1 : ℂ), 1; 0, -1] ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (unitaryCenter_rep_iff _ N).1 h (Multiplicative.ofAdd 1)
  have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 h1) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h2
  norm_num [Matrix.star_apply] at h2

omit [VecG.IsUnitaryCocycle ω] in
/-- Value. In the unitary centre of the `G`-graded vector spaces the matrix of the adjoint of a
morphism is the conjugate transpose of its matrix. -/
theorem mat_adjoint [IsMonoidalStarCategory (VecG ℂ ω)]
    {X Y : (unitaryCenter (VecG ℂ ω)).FullSubcategory} (f : X ⟶ Y) :
    VecG.mat ((DrinfeldCenter.forget _).map (unitaryCenterAdjoint.dagger f).hom) =
      (VecG.mat ((DrinfeldCenter.forget _).map f.hom)).conjTranspose :=
  rfl

end VecG

section Star

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [D : TensorCat.DaggerCategory C]

/-- Property. For the daggers that are not asked to be conjugate-linear, the notion is
`CategoryTheory.Center.unitary`. -/
theorem unitaryCenter_iff_unitary [E : CategoryTheory.DaggerCategory C]
    (h : ∀ (X Y : C) (f : X ⟶ Y), E.dagger f = D.dagger f) (X : DrinfeldCenter C) :
    unitaryCenter C X ↔ Center.unitary C X := by
  refine forall_congr' fun U => ?_
  change D.dagger (halfBraiding X U).hom = _ ↔ IsUnitary (halfBraiding X U).hom
  rw [← h]
  refine ⟨fun he => ⟨?_, ?_⟩, fun he => ?_⟩
  · rw [he, Iso.hom_inv_id]
  · rw [he, Iso.inv_hom_id]
  · exact (cancel_epi _).1 (he.hom_dagger_id.trans (Iso.hom_inv_id _).symm)

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Property (Müger). With these adjoints the unitary centre of a monoidal ∗-category is a monoidal
∗-category, and its braiding is unitary. -/
theorem isMonoidalStarCategory [IsMonoidalStarCategory C] :
    letI := unitaryCenterAdjoint (C := C)
    IsMonoidalStarCategory (unitaryCenter C).FullSubcategory ∧
      ∀ X Y : (unitaryCenter C).FullSubcategory, dagger (β_ X Y).hom = (β_ X Y).inv :=
  ⟨isMonoidalStarCategory_unitaryCenter, unitaryCenterAdjoint_braiding⟩

/-- Property (Müger). If the dagger of the category is positive, so is that of the unitary
centre. -/
theorem eq_zero_of_dagger_comp_self [IsMonoidalStarCategory C]
    (h : ∀ {X Y : C} (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
    {X Y : (unitaryCenter C).FullSubcategory} (f : X ⟶ Y)
    (hf : unitaryCenterAdjoint.dagger f ≫ f = 0) : f = 0 :=
  ObjectProperty.hom_ext _ <| hom_ext <| h _ <|
    congrArg (fun e : Y ⟶ Y => (forget C).map e.hom) hf

/-- Property. These adjoints are the only dagger of the unitary centre for which the forgetful
functor to the category commutes with the daggers. -/
theorem isDaggerFunctor_iff [IsMonoidalStarCategory C]
    (d : TensorCat.DaggerCategory (unitaryCenter C).FullSubcategory) :
    IsDaggerFunctor ((unitaryCenter C).ι ⋙ forget C) ↔ d = unitaryCenterAdjoint := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨dag, h1, h2⟩ := d
    have hd : @dag = @DaggerCategory.dagger _ _ _ _ unitaryCenterAdjoint := by
      funext X Y
      ext f
      exact (forget C).map_injective (h f)
    subst hd
    rfl
  · subst h
    exact fun _ _ _ => rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Example. In a unitary braided fusion category the braiding with an object is a unitary
half-braiding. -/
theorem unitaryCenter_ofBraided [BraidedCategory C] [IsFusion ℂ C] [IsUnitaryBraidedFusion C]
    (X : C) : unitaryCenter C ((ofBraided C).obj X) :=
  fun U => IsUnitaryBraidedFusion.dagger_braiding X U

/-- Property (Müger). Every object of the centre of a C*-fusion category is isomorphic to an object
of the unitary centre. -/
theorem exists_iso [IsFusion ℂ C] [IsCStarFusion C] (X : DrinfeldCenter C) :
    ∃ Y, unitaryCenter C Y ∧ Nonempty (Y ≅ X) :=
  exists_unitary_halfBraiding_iso X

end Star

end Published3.UnitaryCenterSanity
