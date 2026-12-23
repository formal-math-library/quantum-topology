import Canon.Other.Proofs.Skein.SkeinModule.Map
import Canon.Other.Proofs.Skein.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Stacking

/-!
# The Kauffman bracket skein algebra of an oriented surface

The skein module of a thickened surface, multiplied by stacking, is an associative algebra with
the empty link as unit.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace Skein

lemma isOrientationPreserving_affineHeight {g : openUnitInterval → openUnitInterval} {c d : ℝ}
    (hc : 0 < c) (hg : ∀ t, (g t : ℝ) = c * t + d) (hgd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) g) :
    IsOrientationPreserving heightOrientation heightOrientation g := by
  intro t
  have hval : ∀ u : openUnitInterval, PreservesOrientationAt heightOrientation
      ManifoldOrientation.real Subtype.val u := fun u =>
    ManifoldOrientation.isOrientationPreserving_restrict _ _ u
  have hvd : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  refine (hval (g t)).of_comp_left ?_ (hvd _) (hgd t)
  have haff : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) fun x : ℝ => c * x + d :=
    mdifferentiable_iff_differentiable.2 (by fun_prop)
  rw [show Subtype.val ∘ g = (fun x : ℝ => c * x + d) ∘ Subtype.val from funext hg]
  refine PreservesOrientationAt.comp ?_ (hval t) (haff _) (hvd t)
  have hD : differential 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => c * x + d) (t : ℝ) =
      c • ContinuousLinearMap.id ℝ ℝ := by
    show mfderiv 𝓘(ℝ) 𝓘(ℝ) _ _ = _
    rw [mfderiv_eq_fderiv]
    exact (((hasFDerivAt_id (t : ℝ)).const_mul c).add_const d).fderiv
  show PreservesOrientation (differential 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => c * x + d) (t : ℝ)).toLinearMap
    (ManifoldOrientation.real.orient t) (ManifoldOrientation.real.orient _)
  rw [hD]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (by simp [hc])

lemma isOrientationPreserving_vmap (o : ManifoldOrientation I F) (J : Subinterval) :
    IsOrientationPreserving (thickeningOrientation o) (thickeningOrientation o) (J.vmap F) := by
  have hg : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) J.toFun :=
    (Subinterval.isLocalDiffeomorph_toFun J).contMDiff.mdifferentiable (by simp)
  exact (isOrientationPreserving_id o).prodMap
    (isOrientationPreserving_affineHeight (c := J.hi - J.lo)
      (sub_pos.2 J.lt) (fun t => add_comm _ _) hg) mdifferentiable_id hg

lemma isOrientationPreserving_raise (o : ManifoldOrientation I F) :
    IsOrientationPreserving (thickeningOrientation o) (thickeningOrientation o) raise := by
  rw [raise_eq_vmap]
  exact isOrientationPreserving_vmap o upperHalf

lemma isOrientationPreserving_lower (o : ManifoldOrientation I F) :
    IsOrientationPreserving (thickeningOrientation o) (thickeningOrientation o) lower := by
  rw [lower_eq_vmap]
  exact isOrientationPreserving_vmap o lowerHalf

end Skein

open Skein

/-- The Kauffman bracket skein algebra `K(F)` of an oriented surface `F` over `R` at the unit `A`:
the skein module of `F × (0, 1)`, an algebra by the stacking product of `SkeinAlgebra.instRing`
and `SkeinAlgebra.instAlgebra`.

-/
def SkeinAlgebra (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  SkeinModule (thickeningOrientation o) R A

variable (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

namespace SkeinAlgebra

instance : AddCommGroup (SkeinAlgebra o R A) :=
  inferInstanceAs (AddCommGroup (SkeinModule _ _ _))

instance : Module R (SkeinAlgebra o R A) :=
  inferInstanceAs (Module R (SkeinModule _ _ _))

/-- The class of a framed link in the skein algebra.
-/
def mk (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : SkeinAlgebra o R A :=
  SkeinModule.mk _ _ _ L

/-- The product of the skein algebra as a bilinear map: a pair of links goes to the union of the
first pushed into the upper half of the thickening and the second pushed into the lower half.

-/
def mulHom : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A :=
  SkeinModule.union₂ R _ (o := thickeningOrientation o) (o₂ := thickeningOrientation o)
    contMDiff_raise raise_injective (isOrientationPreserving_raise o)
    contMDiff_lower lower_injective (isOrientationPreserving_lower o) disjoint_range_raise_lower

theorem mulHom_mk (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    mulHom o R A (mk o R A L) (mk o R A K) = mk o R A (L.stack K) :=
  SkeinModule.union₂_mk ..

theorem induction_on {P : SkeinAlgebra o R A → Prop} (x : SkeinAlgebra o R A) (h0 : P 0)
    (hmk : ∀ (r : R) L, P (r • mk o R A L)) (hadd : ∀ x y, P x → P y → P (x + y)) : P x :=
  SkeinModule.induction_on x h0 hmk hadd

theorem mk_eq_of_isIsotopic {L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (h : L.IsIsotopic K) : mk o R A L = mk o R A K :=
  SkeinModule.mk_eq_mk_of_isIsotopic h

theorem mulHom_assoc (x y z : SkeinAlgebra o R A) :
    mulHom o R A (mulHom o R A x y) z = mulHom o R A x (mulHom o R A y z) := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk r L =>
  induction y using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp_all
  | hmk s K =>
  induction z using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk t M =>
  simp [map_smul, mulHom_mk, smul_comm t, mk_eq_of_isIsotopic o R A (L.stack_assoc K M)]

instance : One (SkeinAlgebra o R A) := ⟨mk o R A (FramedLink.emptyLink _ _)⟩

theorem mulHom_one_left (x : SkeinAlgebra o R A) : mulHom o R A 1 x = x := by
  show mulHom o R A (mk o R A _) x = x
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk r L => rw [map_smul, mulHom_mk, mk_eq_of_isIsotopic o R A L.empty_stack]

theorem mulHom_one_right (x : SkeinAlgebra o R A) : mulHom o R A x 1 = x := by
  show mulHom o R A x (mk o R A _) = x
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk r L => rw [LinearMap.map_smul₂, mulHom_mk, mk_eq_of_isIsotopic o R A L.stack_empty]

/-- The ring `K(F)` of the skein algebra: the skein module with product `x * y = mulHom x y`, so
that of two links the first is stacked above the second, and unit the class of the empty link.

-/
instance instRing : Ring (SkeinAlgebra o R A) where
  __ := (inferInstance : AddCommGroup (SkeinAlgebra o R A))
  mul x y := mulHom o R A x y
  left_distrib x y z := map_add _ y z
  right_distrib x y z := LinearMap.map_add₂ _ x y z
  zero_mul x := LinearMap.map_zero₂ _ x
  mul_zero x := map_zero _
  mul_assoc := mulHom_assoc o R A
  one_mul := mulHom_one_left o R A
  mul_one := mulHom_one_right o R A

/-- The `R`-algebra structure of the skein algebra: scalars act as on the skein module, so `r` is
`r` times the empty link and is central.
-/
instance instAlgebra : Algebra R (SkeinAlgebra o R A) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ _ r x y) (fun r _ y => map_smul _ r y)

theorem mk_mul_mk (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    mk o R A L * mk o R A K = mk o R A (L.stack K) :=
  mulHom_mk o R A L K

theorem one_eq_mk : (1 : SkeinAlgebra o R A) = mk o R A (FramedLink.emptyLink _ _) := rfl

end SkeinAlgebra

end Canon
