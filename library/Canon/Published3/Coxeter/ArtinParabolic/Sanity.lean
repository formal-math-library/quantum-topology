import Canon.Published3.Coxeter.ArtinParabolic
import Canon.Published3.Coxeter.CosetAction
import Canon.Published3.Coxeter.CosetComplex

/-!
# Tests for the natural homomorphism of a standard parabolic subgroup

The natural homomorphism sends generators to generators, has the image `A_T` and is injective, a
theorem of van der Lek.  It lies over the homomorphism between the Coxeter groups.
-/

namespace Published3.Coxeter.ArtinParabolicSanity

open CoxeterMatrix CoxeterSystem

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

/-- Value. The natural homomorphism sends generators to generators. -/
theorem artinParabolicHom_braidGenerator (t : T) :
    artinParabolicHom M T ((M.restrict T).braidGenerator t) = M.braidGenerator t :=
  BraidGroup.lift_braidGenerator _ _ t

/-- Property. The image of the natural homomorphism is the standard parabolic subgroup. -/
theorem range_artinParabolicHom : (artinParabolicHom M T).range = artinParabolicSubgroup M T := by
  rw [MonoidHom.range_eq_map, ← (M.restrict T).closure_range_braidGenerator, MonoidHom.map_closure,
    artinParabolicSubgroup, ← Set.range_comp]
  congr 1
  ext x
  simp [artinParabolicHom_braidGenerator]

/-- Property. The natural homomorphism lies over the homomorphism between the Coxeter groups. -/
theorem toCoxeterGroup_artinParabolicHom (g : (M.restrict T).BraidGroup) :
    BraidGroup.toCoxeterGroup M (artinParabolicHom M T g) =
      M.toCoxeterSystem.restrictHom T (BraidGroup.toCoxeterGroup (M.restrict T) g) := by
  refine DFunLike.congr_fun (f := (BraidGroup.toCoxeterGroup M).comp (artinParabolicHom M T))
    (g := (M.toCoxeterSystem.restrictHom T).comp (BraidGroup.toCoxeterGroup (M.restrict T)))
    (BraidGroup.hom_ext fun t => ?_) g
  rw [MonoidHom.comp_apply, artinParabolicHom_braidGenerator, MonoidHom.comp_apply,
    BraidGroup.toCoxeterGroup_braidGenerator, BraidGroup.toCoxeterGroup_braidGenerator,
    ← toCoxeterSystem_simple, ← toCoxeterSystem_simple]
  exact ((M.restrict T).toCoxeterSystem.lift_apply_simple (G := M.Group)
    (fun i j => M.toCoxeterSystem.simple_mul_simple_pow i j) t).symm

/-- Property. The natural homomorphism is injective: the Artin group of the subsystem on `T` is the
standard parabolic subgroup `A_T`. -/
theorem injective_artinParabolicHom : Function.Injective (artinParabolicHom M T) := by
  set e : minLeftCosetReps M.toCoxeterSystem T :=
    ⟨1, fun t _ => M.toCoxeterSystem.not_isRightDescent_one t⟩ with he
  have key : ∀ g a : (M.restrict T).BraidGroup,
      cosetAction M.toCoxeterSystem T (artinParabolicHom M T g) (e, a) = (e, g * a) := fun g a => by
    have hg : g ∈ Subgroup.closure (Set.range (M.restrict T).braidGenerator) := by
      rw [(M.restrict T).closure_range_braidGenerator]
      trivial
    induction hg using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      rw [artinParabolicHom_braidGenerator, cosetAction, BraidGroup.lift_braidGenerator]
      exact cosetPerm_of_eq _ a (by rw [he, mul_one, one_mul])
    | one => rw [map_one, map_one, Equiv.Perm.one_apply, one_mul]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
    | inv x _ hx => rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hx, mul_inv_cancel_left]
  intro g h hgh
  have h1 := key g 1
  rw [hgh, key, mul_one, mul_one] at h1
  exact (congrArg Prod.snd h1).symm

end Published3.Coxeter.ArtinParabolicSanity
