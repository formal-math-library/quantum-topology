/-
Mapping cylinders of maps of simplicial sets.
-/
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Mapping cylinders of simplicial sets

The mapping cylinder of a map `f : A ⟶ B` of simplicial sets is the cylinder `A × Δ[1]` with its
end `A × {1}` glued to `B` along `f`.

## Main definitions

* `Published3.SimplicialMappingCylinder f`: the mapping cylinder of `f`.
* `Published3.SimplicialMappingCylinder.body`: the map from the cylinder `A × Δ[1]`.
* `Published3.SimplicialMappingCylinder.start`, `Published3.SimplicialMappingCylinder.top`: the
  inclusions of `A` at the free end and of `B` at the glued end.
* `Published3.SimplicialMappingCylinder.retraction`, `Published3.SimplicialMappingCylinder.push`:
  the retraction to `B` and the homotopy that deforms the mapping cylinder into `B`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace Published3

variable {A B : SSet.{u}}

/-- The mapping cylinder of a map `f : A ⟶ B` of simplicial sets: the union of the cylinder
`A × Δ[1]` and of `B`, in which the simplex `(a, 1)` of the cylinder is identified with `f a`.

Original citation: Riehl (2014), Categorical homotopy theory, p.84.
See more: Lurie, Kerodon, Example 5.3.2.13 (Tag 0366); Druţu, Kapovich, Geometric Group Theory
Convention: spaces are simplicial sets and the interval is the simplicial set `Δ[1]`. -/
noncomputable def SimplicialMappingCylinder (f : A ⟶ B) : SSet.{u} :=
  pushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) f

namespace SimplicialMappingCylinder

/-- At the end `1` of the cylinder the homotopy `(a, s), t ↦ (a, max s t)` is constant. -/
theorem whiskerRight_max (A : SSet.{u}) :
    SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ (α_ A Δ[1] Δ[1]).hom ≫ A ◁ HigherCat.intervalMax =
      fst _ _ ≫ SSet.ι₁ := by
  ext : 1
  · simp
  · have h : SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ (α_ A Δ[1] Δ[1]).hom ≫ snd _ _ =
        snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
      ext : 1 <;> simp [SSet.comp_const]
    simp only [Category.assoc, whiskerLeft_snd, SSet.ι₁_snd, SSet.comp_const]
    rw [reassoc_of% h, HigherCat.lift_const_one_id_intervalMax, SSet.comp_const]

/-- The homotopy `(a, s), t ↦ (a, max s t)` starts at the identity of the cylinder. -/
theorem ι₀_max (A : SSet.{u}) :
    SSet.ι₀ ≫ (α_ A Δ[1] (Δ[1] : SSet.{u})).hom ≫ A ◁ HigherCat.intervalMax = 𝟙 _ := by
  ext : 1
  · simp
  · have h : SSet.ι₀ ≫ (α_ A Δ[1] (Δ[1] : SSet.{u})).hom ≫ snd _ _ =
        snd _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
      ext : 1 <;> simp [SSet.comp_const]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% h, HigherCat.lift_id_const_zero_intervalMax, Category.comp_id,
      Category.id_comp]

/-- The homotopy `(a, s), t ↦ (a, max s t)` ends at the projection to the end `1`. -/
theorem ι₁_max (A : SSet.{u}) :
    SSet.ι₁ ≫ (α_ A Δ[1] (Δ[1] : SSet.{u})).hom ≫ A ◁ HigherCat.intervalMax =
      fst _ _ ≫ SSet.ι₁ := by
  ext : 1
  · simp
  · have h : SSet.ι₁ ≫ (α_ A Δ[1] (Δ[1] : SSet.{u})).hom ≫ snd _ _ =
        snd _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
      ext : 1 <;> simp [SSet.comp_const]
    simp only [Category.assoc, whiskerLeft_snd, SSet.ι₁_snd, SSet.comp_const]
    rw [reassoc_of% h, HigherCat.lift_id_const_one_intervalMax, SSet.comp_const]

variable (f : A ⟶ B)

/-- The map of the cylinder `A × Δ[1]` to the mapping cylinder of `f : A ⟶ B`.  It is injective
away from the end `A × {1}`, where it is `f`.

Original citation: Riehl (2014), Categorical homotopy theory, p.84.
See more: Lurie, Kerodon, Example 5.3.2.13 (Tag 0366); Druţu, Kapovich, Geometric Group Theory -/
noncomputable def body : A ⊗ Δ[1] ⟶ SimplicialMappingCylinder f :=
  pushout.inl _ _

/-- The inclusion of `B` in the mapping cylinder of `f : A ⟶ B`, as the end to which the cylinder
is glued.

Original citation: Riehl (2014), Categorical homotopy theory, p.84.
See more: Lurie, Kerodon, Example 5.3.2.13 (Tag 0366); Druţu, Kapovich, Geometric Group Theory -/
noncomputable def top : B ⟶ SimplicialMappingCylinder f :=
  pushout.inr _ _

/-- The inclusion of `A` in the mapping cylinder of `f : A ⟶ B`, as the free end `A × {0}` of the
cylinder.

Original citation: Riehl (2014), Categorical homotopy theory, p.84.
See more: Lurie, Kerodon, Example 5.3.2.13 (Tag 0366); Druţu, Kapovich, Geometric Group Theory -/
noncomputable def start : A ⟶ SimplicialMappingCylinder f :=
  SSet.ι₀ ≫ body f

/-- The retraction of the mapping cylinder of `f : A ⟶ B` to `B`: it sends the simplex `(a, s)` of
the cylinder to `f a`. -/
noncomputable def retraction : SimplicialMappingCylinder f ⟶ B :=
  pushout.desc (fst _ _ ≫ f) (𝟙 B) (by simp)

/-- The square that defines the mapping cylinder is still a pushout after the product with the
interval. -/
theorem isPushout_whiskerRight :
    IsPushout (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) (f ▷ Δ[1]) (body f ▷ Δ[1]) (top f ▷ Δ[1]) :=
  (IsPushout.of_hasPushout _ _).map (tensorRight (Δ[1] : SSet.{u}))

/-- The deformation of the mapping cylinder of `f : A ⟶ B` into its end `B`: a homotopy from the
identity to the retraction, which moves the simplex `(a, s)` of the cylinder along `(a, max s t)`
and leaves `B` where it is.

Original citation: Riehl (2014), Categorical homotopy theory, p.84.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705; Lurie, Kerodon, Example 5.3.2.13 (Tag
0366) -/
noncomputable def push :
    SSet.Homotopy (𝟙 (SimplicialMappingCylinder f)) (retraction f ≫ top f) where
  h := (isPushout_whiskerRight f).desc
    ((α_ A Δ[1] Δ[1]).hom ≫ A ◁ HigherCat.intervalMax ≫ body f) (fst _ _ ≫ top f) (by
      rw [reassoc_of% whiskerRight_max A, whiskerRight_fst_assoc]
      exact congrArg (fst A Δ[1] ≫ ·) pushout.condition)
  h₀ := by
    refine pushout.hom_ext ?_ ?_
    · refine Eq.trans (congrArg (SSet.ι₀ ≫ ·) ((isPushout_whiskerRight f).inl_desc _ _ _)) ?_
      exact (reassoc_of% ι₀_max A) (body f)
    · exact congrArg (SSet.ι₀ ≫ ·) ((isPushout_whiskerRight f).inr_desc _ _ _)
  h₁ := by
    refine pushout.hom_ext ?_ ?_
    · refine Eq.trans (congrArg (SSet.ι₁ ≫ ·) ((isPushout_whiskerRight f).inl_desc _ _ _)) ?_
      refine ((reassoc_of% ι₁_max A) (body f)).trans ?_
      refine (congrArg (fst A Δ[1] ≫ ·) pushout.condition).trans ?_
      exact (pushout.inl_desc_assoc (fst A Δ[1] ≫ f) (𝟙 B) (by simp) (top f)).symm
    · refine Eq.trans (congrArg (SSet.ι₁ ≫ ·) ((isPushout_whiskerRight f).inr_desc _ _ _)) ?_
      exact (pushout.inr_desc_assoc (fst A Δ[1] ≫ f) (𝟙 B) (by simp) (top f)).symm
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end SimplicialMappingCylinder

end Published3
