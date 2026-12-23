import Canon.Other.Proofs.Lemmas.Category.Mat.Additive
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleBracket
import Canon.Other.Proofs.LinkHomology.BarNatan.Grading
import Canon.Other.Proofs.LinkHomology.BarNatan.ToDotted

/-!
# The graded bracket in the category of dotted cobordisms

Bar-Natan's `Kh` of a tangle diagram: the bracket with the column of degree `r` shifted by
`r + n₊ - n₋`. Its edges are saddles, of degree `-1`, so all its differentials have degree zero.
-/

namespace Canon

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram

variable {b : ℕ} (D : VirtualTangleDiagram b) (k : Type*) [CommRing k]

namespace VirtualTangleDiagram

variable {k} in
/-- The functor to dotted cobordisms takes a multiple of a cobordism into its degree. -/
theorem toDotted_map_smul_mem {X Y : UndottedCob k b} (c : k)
    (f : Cobordism X.smoothing Y.smoothing) (hf : f.IsUndotted) (d : ℤ) (hd : f.degree = d) :
    (UndottedCob.toDotted k b).map (c • UndottedCob.ofCobordism f hf : X ⟶ Y) ∈
      DottedCob.homogeneous k d _ _ := by
  subst hd
  show localToDotted X.smoothing Y.smoothing (c • localClass (localRelations k) f) ∈ _
  rw [map_smul, localToDotted_localClass]
  exact Submodule.smul_mem _ c (DottedCob.ofCobordism_mem_homogeneous (X := (⟨X.smoothing⟩ : DottedCob k b))
    (Y := ⟨Y.smoothing⟩) f)

variable {D k} in
/-- A signed edge between consecutive columns has degree `-1` among dotted cobordisms. -/
theorem toDotted_edgeEntry_mem (hD : D.IsPlanar) (B B' : Finset (Fin D.numCrossings)) :
    (UndottedCob.toDotted k b).map (edgeEntry k hD B B') ∈
      DottedCob.homogeneous k (-1) _ _ := by
  by_cases h : B ⋖ B'
  · rw [edgeEntry, dif_pos h]
    exact toDotted_map_smul_mem _ _ _ _ (degree_stateSaddle hD h)
  · rw [edgeEntry_of_not_covBy h]
    refine (congrArg (· ∈ DottedCob.homogeneous k (-1) _ _)
      (Functor.map_zero (UndottedCob.toDotted k b) _ _)).mpr ?_
    exact Submodule.zero_mem _

/-- The summands of the graded bracket in degree `r`: the smoothings of the states, shifted by
`r + n₊ - n₋`. -/
noncomputable def gradedBracketObj (hD : D.IsPlanar) (r : ℤ) : Mat_ (GradedDottedCob k b) where
  ι := D.Layer r
  X B := ⟨⟨stateSmoothing hD B.1⟩, r + D.numPositive - D.numNegative⟩

variable {D k} in
/-- The change of shift between consecutive columns is the degree of a saddle. -/
theorem shift_sub_shift (r : ℤ) :
    r + (D.numPositive : ℤ) - D.numNegative - (r + 1 + D.numPositive - D.numNegative) = -1 := by
  ring

/-- The differential of the graded bracket: the matrix of the signed edges. -/
noncomputable def gradedBracketHom (hD : D.IsPlanar) (r : ℤ) :
    D.gradedBracketObj k hD r ⟶ D.gradedBracketObj k hD (r + 1) :=
  fun i j => ⟨(UndottedCob.toDotted k b).map (edgeEntry k hD i.1 j.1),
    (congrArg (fun e => DottedCob.homogeneous k e _ _) (shift_sub_shift (D := D) r)).symm ▸
      toDotted_edgeEntry_mem hD i.1 j.1⟩

/-- The differential of the graded bracket squares to zero. -/
theorem gradedBracketHom_comp (hD : D.IsPlanar) (r : ℤ) :
    D.gradedBracketHom k hD r ≫ D.gradedBracketHom k hD (r + 1) = 0 := by
  refine Mat_.hom_ext _ _ fun i l => ?_
  refine (Mat_.comp_apply _ _ i l).trans ((GradedDottedCob.forget k b).map_injective ?_)
  refine ((GradedDottedCob.forget k b).map_sum _ _).trans ?_
  refine Eq.trans (b := (UndottedCob.toDotted k b).map
    (∑ j : D.Layer (r + 1), edgeEntry k hD i.1 j.1 ≫ edgeEntry k hD j.1 l.1)) ?_ ?_
  · refine Eq.trans ?_ ((UndottedCob.toDotted k b).map_sum _ _).symm
    exact Finset.sum_congr rfl fun j _ => ((UndottedCob.toDotted k b).map_comp _ _).symm
  · exact (congrArg (UndottedCob.toDotted k b).map
      (sum_edgeEntry_comp hD (fun _ => Equiv.refl _) i l)).trans
        (Functor.map_zero (UndottedCob.toDotted k b) _ _)

/-- The graded bracket `Kh(D)` of a planar tangle diagram in the category of dotted cobordisms:
degree `r` is the column of the smoothings of the states with `r + n₋` crossings smoothed to `1`,
shifted by `r + n₊ - n₋`, and the differential is that of the bracket read among dotted
cobordisms, of degree zero.



-/
noncomputable def gradedBracket (hD : D.IsPlanar) :
    CochainComplex (Mat_ (GradedDottedCob k b)) ℤ :=
  CochainComplex.of (D.gradedBracketObj k hD) (D.gradedBracketHom k hD)
    (D.gradedBracketHom_comp k hD)

end VirtualTangleDiagram

end Canon
