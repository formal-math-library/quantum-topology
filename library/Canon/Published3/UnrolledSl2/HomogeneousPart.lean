/-
The category of weight modules of the unrolled quantum group of `sl(2)` is graded by `ℂ / 2ℤ`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition
import Mathlib.LinearAlgebra.Projection

/-!
# The homogeneous parts of a weight module

The weights of a weight module `X` over the unrolled quantum group of `sl(2)` are complex numbers,
and its generators shift them by `2`, `-2` or `0`. So `X` is the direct sum of submodules `X_g`, one
for each class `g` of `ℂ / 2ℤ`: the part `X_g` is the sum of the weight spaces with a weight in `g`.
In this way the category of weight modules is the direct sum of the categories of the modules of one
degree.

## Main definitions

* `Published3.UnrolledSl2.homogeneousPart X g`: the subspace `X_g`.
* `Published3.UnrolledSl2.homogeneousModule X g`: the same as a weight module.
* `Published3.UnrolledSl2.homogeneousDecomposition X`: the module `X` as the direct sum of its
  homogeneous parts.
-/

open CategoryTheory Limits QuantumGroup QuantumGroup.UnrolledSl2

noncomputable section

namespace Published3.UnrolledSl2

variable {r : ℕ} (X : WeightModuleB r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The part of degree `g` of a weight module: the sum of its weight spaces with a weight in the
class `g` of `ℂ / 2ℤ`. -/
def homogeneousPart : Submodule ℂ X.obj.V :=
  ⨆ μ ∈ {μ : ℂ | (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g},
    Module.End.eigenspace (X.obj.ρ H) μ

/-- The sum of the parts of the other degrees: the sum of the weight spaces with a weight outside
the class `g`. -/
def complementaryPart : Submodule ℂ X.obj.V :=
  ⨆ μ ∈ {μ : ℂ | (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g}ᶜ,
    Module.End.eigenspace (X.obj.ρ H) μ

/-- A weight module is the direct sum of its part of degree `g` and the sum of the other parts. -/
theorem isCompl_homogeneousPart : IsCompl (homogeneousPart X g) (complementaryPart X g) := by
  constructor
  · exact (Module.End.eigenspaces_iSupIndep (X.obj.ρ H)).disjoint_biSup_biSup disjoint_compl_right
  · rw [codisjoint_iff, homogeneousPart, complementaryPart, ← iSup_union, Set.union_compl_self,
      iSup_univ, X.iSup_eigenspace]

open Classical in
/-- The projection onto the part of degree `g` keeps the vectors with a weight in `g` and sends
those with a weight in another class to zero. -/
theorem projection_apply (μ : ℂ) (v : X.obj.V) (hv : X.obj.ρ H v = μ • v) :
    (homogeneousPart X g).projection _ (isCompl_homogeneousPart X g) v =
      if (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g then v else 0 := by
  have hi : v ∈ Module.End.eigenspace (X.obj.ρ H) μ := Module.End.mem_eigenspace_iff.2 hv
  split_ifs with hg
  · exact Submodule.projection_apply_of_mem_left _ (Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem hg hi))
  · exact Submodule.projection_apply_of_mem_right _ (Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem hg hi))

/-- The projection onto the part of degree `g`, as a morphism of representations. -/
def projectionHom : X.obj ⟶ X.obj :=
  ⟨(homogeneousPart X g).projection _ (isCompl_homogeneousPart X g), by
    classical
    obtain ⟨ι, _, b, wt, hb⟩ := Module.End.exists_basis_of_iSup_eigenspace _ X.iSup_eigenspace
    have h : (homogeneousPart X g).projection _ (isCompl_homogeneousPart X g) =
        Module.End.classProj b wt (fun μ : ℂ => (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) g :=
      b.ext fun i => by
        rw [Module.End.classProj_basis, projection_apply X g _ _ (hb i)]
        congr
    rw [h]
    exact WeightModuleB.isRepHom_classProj X b wt hb g⟩

/-- The part of degree `g` is stable under the action of the algebra. -/
theorem isStable_homogeneousPart : X.obj.IsStable (homogeneousPart X g) := by
  have h := Hopf.FDRep.isStable_range (projectionHom X g)
  rwa [projectionHom, Submodule.range_projection] at h

/-- The part of degree `g` of a weight module, as a weight module. -/
def homogeneousModule : WeightModuleB r :=
  ⟨X.obj.sub (homogeneousPart X g) (isStable_homogeneousPart X g),
    WeightModuleB.isWeightModule_sub X _ _⟩

/-- The weights of the part of degree `g` lie in the class `g`. -/
theorem hasDegree_homogeneousModule :
    WeightModuleB.hasDegree r g (homogeneousModule X g) := fun μ hμ => by
  classical
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hv := projection_apply X g μ w.1 (congrArg Subtype.val hw.apply_eq_smul)
  rw [Submodule.projection_apply_of_mem_left _ w.2] at hv
  by_contra hg
  exact hw.2 (Subtype.ext (hv.trans (if_neg hg)))

/-- The projection of a weight module onto its part of degree `g`, as a morphism to that part. -/
def toHomogeneousModule : X ⟶ homogeneousModule X g :=
  ObjectProperty.homMk (Hopf.FDRep.subLift (projectionHom X g) _ (isStable_homogeneousPart X g)
    fun v => Submodule.projection_apply_mem _ v)

/-- The inclusion of the part of degree `g` of a weight module. -/
def ofHomogeneousModule : homogeneousModule X g ⟶ X :=
  ObjectProperty.homMk (Hopf.FDRep.subInclusion X.obj _ (isStable_homogeneousPart X g))

/-- Morphisms of weight modules that agree on the weight vectors are equal. -/
theorem hom_ext_weight {X Y : WeightModuleB r} {f f' : X ⟶ Y}
    (h : ∀ (μ : ℂ) (v : X.obj.V), X.obj.ρ H v = μ • v → f.hom.1 v = f'.hom.1 v) : f = f' := by
  obtain ⟨ι, _, b, wt, hb⟩ := Module.End.exists_basis_of_iSup_eigenspace _ X.iSup_eigenspace
  ext1
  exact Subtype.ext (b.ext fun i => h _ _ (hb i))

/-- There is no non-zero morphism between homogeneous modules of different degrees. -/
theorem eq_zero_of_hasDegree {X Y : WeightModuleB r} {g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hX : WeightModuleB.hasDegree r g X) (hY : WeightModuleB.hasDegree r h Y) (hgh : g ≠ h)
    (f : X ⟶ Y) : f = 0 := by
  refine hom_ext_weight fun μ v hv => ?_
  by_contra hf
  have hv0 : v ≠ 0 := fun h0 => hf (by rw [h0, map_zero, map_zero])
  have hfv : Y.obj.ρ H (f.hom.1 v) = μ • f.hom.1 v := by
    rw [← map_smul, ← hv]
    exact (LinearMap.congr_fun (f.hom.2 H) v).symm
  exact hgh ((hX μ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩)).symm.trans (hY μ
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hfv, hf⟩)))

/-- A weight module is the sum of finitely many of its homogeneous parts. -/
theorem exists_sum_eq_id : ∃ S : Finset (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
    ∑ g ∈ S, toHomogeneousModule X g ≫ ofHomogeneousModule X g = 𝟙 X := by
  classical
  obtain ⟨ι, _, b, wt, hb⟩ := Module.End.exists_basis_of_iSup_eigenspace _ X.iSup_eigenspace
  refine ⟨Finset.univ.image fun i => (wt i : ℂ ⧸ _), ?_⟩
  ext1
  refine Subtype.ext (b.ext fun i => ?_)
  rw [WeightModuleB.sum_hom_apply, Finset.sum_eq_single (wt i : ℂ ⧸ _)]
  · exact (projection_apply X _ _ _ (hb i)).trans (if_pos rfl)
  · exact fun g _ hg => (projection_apply X g _ _ (hb i)).trans (if_neg (Ne.symm hg))
  · exact fun h => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h

/-- A bicone over an infinite family is a direct sum when finitely many of the projections, followed
by the inclusions, add up to the identity. -/
def isBilimitOfFinset {C : Type*} [Category C] [Preadditive C] {J : Type*} {f : J → C}
    (b : Bicone f) (S : Finset J) (total : ∑ j ∈ S, b.π j ≫ b.ι j = 𝟙 b.pt) : b.IsBilimit where
  isLimit := Fan.IsLimit.mk _ (fun s => ∑ j ∈ S, s.proj j ≫ b.ι j)
    (fun s j => by
      have h : s.proj j ≫ b.ι j ≫ (∑ i ∈ S, b.π i ≫ b.ι i) ≫ b.π j = s.proj j := by
        rw [total, Category.id_comp, bicone_ι_π_self, Category.comp_id]
      refine Eq.trans ?_ h
      change (∑ i ∈ S, s.proj i ≫ b.ι i) ≫ b.π j = _
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp
      · simp [bicone_ι_π_ne b hij])
    (fun s (m : s.pt ⟶ b.pt) hm => by
      rw [← Category.comp_id m, ← total, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ b.ι j) (hm j)))
  isColimit := Cofan.IsColimit.mk _ (fun s => ∑ j ∈ S, b.π j ≫ s.inj j)
    (fun s j => by
      have h : b.ι j ≫ (∑ i ∈ S, b.π i ≫ b.ι i) ≫ b.π j ≫ s.inj j = s.inj j := by
        rw [total, Category.id_comp, bicone_ι_π_self_assoc]
      refine Eq.trans ?_ h
      change b.ι j ≫ (∑ i ∈ S, b.π i ≫ s.inj i) = _
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp
      · simp [bicone_ι_π_ne_assoc b (Ne.symm hij), bicone_ι_π_ne_assoc b hij])
    (fun s (m : b.pt ⟶ s.pt) hm => by
      rw [← Category.id_comp m, ← total, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => (Category.assoc _ _ _).trans
        (congrArg (b.π j ≫ ·) (hm j)))

/-- **The grading of the category of weight modules** of the unrolled quantum group of `sl(2)` by
`ℂ / 2ℤ`: a weight module `X` is the direct sum of modules `X_g`, one for each class `g` of
`ℂ / 2ℤ`, where all weights of `X_g` lie in `g`. The decomposition consists of the family of the
modules `X_g`, with their inclusions into `X` and the projections of `X` onto them.

See more: bcgp-non-semisimple-tqft p.6
Convention: the source decomposes the category of weight modules into the categories of the modules of one degree; here this is said object by object, as the decomposition of every module. -/
def homogeneousDecomposition :
    Σ F : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → WeightModuleB r, LimitBicone F where
  fst := homogeneousModule X
  snd :=
    { bicone :=
        { pt := X
          π := toHomogeneousModule X
          ι := ofHomogeneousModule X
          ι_π := fun g h => by
            split_ifs with hgh
            · subst hgh
              refine ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun w => Subtype.ext ?_))
              exact Submodule.projection_apply_of_mem_left _ w.2
            · exact eq_zero_of_hasDegree (hasDegree_homogeneousModule X g)
                (hasDegree_homogeneousModule X h) hgh _ }
      isBilimit := isBilimitOfFinset _ (exists_sum_eq_id X).choose
        (exists_sum_eq_id X).choose_spec }

end Published3.UnrolledSl2

end
