import Canon.CobordismProgram.InfiniteLoop.Sanity
import Canon.Lemmas.Links2.SphereSmash
import Canon.Published2.SphereSuspension

/-!
# Tests of the comparison of the two suspensions

* Families of loops `γ` go to the families `γ ∧ S^m`.
* The comparison is natural in the spectrum.
* For `m = 0` it is the isomorphism of `Σ^0 E` with `E ∧ S^0`.
-/

namespace Published2.SphereSuspensionTests

open CategoryTheory Limits SphereSuspension CobordismProgram CobordismProgram.InfiniteLoopSanity
open scoped unitInterval Topology

variable (E : SequentialSpectrum.{0}) (m : ℕ)

/-- The class of a family of loops `γ` goes to the class of the family `γ ∧ S^m`. -/
theorem comparison_family {r : ℕ} {T : TopCat.{0}} (γ : T ⟶ loopStage (spectrumShift E m) r)
    (δ : T ⟶ loopStage (E.smashPair (Fin m → I) (Cube.boundary (Fin m)) 0) (m + r))
    (h : ∀ t z, (δ t).1 z =
      Quot.mk _ ((γ t).1 fun i => z (i.castLE (Nat.le_add_left r m)), fun j => z (j.addNat r))) :
    TopCat.toSSet.map γ ≫ colimit.ι (loopSystem (spectrumShift E m)) r ≫ comparison E m =
      TopCat.toSSet.map δ ≫ colimit.ι (loopSystem _) (m + r) := by
  have e : δ = γ ≫ smashLoop E m r :=
    ConcreteCategory.hom_ext _ _ fun t => GenLoop.ext _ _ fun z => h t z
  refine (congrArg (_ ≫ ·) (colimit.ι_desc (smashCocone E m) r)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (((congrArg TopCat.toSSet.map e).trans (TopCat.toSSet.map_comp _ _)).symm))

/-- The comparison is natural in the spectrum. -/
theorem comparison_naturality {E'} (f : E ⟶ E') (g : spectrumShift E m ⟶ spectrumShift E' m)
    (hg : ∀ r x, SequentialSpectrum.Hom.app g r x = SequentialSpectrum.Hom.app f (m + r) x) :
    infiniteLoop.map g ≫ comparison E' m =
      comparison E m ≫ infiniteLoop.map (SequentialSpectrum.smashPairMap _ _ f 0) := by
  refine colimit.hom_ext fun r => ?_
  have h := comparison_family E' m (loopStageMap g r)
    (smashLoop E m r ≫ loopStageMap (SequentialSpectrum.smashPairMap _ _ f 0) (m + r))
    fun γ z => congrArg (Quot.mk _) (Prod.ext (hg r _).symm rfl)
  refine (ι_colimMap_assoc (loopSystemMap g) r (comparison E' m)).trans (h.trans ?_)
  refine .trans ?_ ((congrArg (· ≫ _) (colimit.ι_desc (smashCocone E m) r)).symm.trans
    (Category.assoc _ _ _))
  refine .trans ?_ (Category.assoc _ _ _).symm
  refine .trans ?_ (congrArg (_ ≫ ·) (ι_colimMap (loopSystemMap _) (m + r)).symm)
  exact (congrArg (· ≫ _) (TopCat.toSSet.map_comp _ _)).trans (Category.assoc _ _ _)

/-- Agreement: the smash product with the cube modulo its boundary is the `m`-fold suspension. -/
theorem nonempty_sphereSmash_iso :
    Nonempty ((Spectrum.sphereSmash m).obj E ≅ sphereSmash E m) :=
  ⟨(SphereSmash.cubeIso m).app E⟩

/-- Equal families of loops at equal stages have equal classes. -/
theorem map_ι_congr {a b : ℕ} (h : a = b) {T : TopCat.{0}} (γ : T ⟶ loopStage E a)
    (δ : T ⟶ loopStage E b)
    (e : ∀ t z, castLevel E h ((γ t).1 fun i => z (i.cast h)) = (δ t).1 z) :
    TopCat.toSSet.map γ ≫ colimit.ι (loopSystem E) a =
      TopCat.toSSet.map δ ≫ colimit.ι (loopSystem E) b := by
  subst h
  rw [show γ = δ from ConcreteCategory.hom_ext _ _ fun t => GenLoop.ext _ _ (e t)]

/-- The smash product with the zero sphere is the spectrum. -/
noncomputable def smashZeroIso : E ≅ sphereSmash E 0 where
  hom :=
    { app _ := ⟨fun x => Quot.mk _ (x, 0), continuous_quot_mk.comp (.prodMk_left 0)⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  inv :=
    { app _ := ⟨Quot.lift (fun p => p.1) fun _ _ h =>
          (h.1.resolve_right fun ⟨i, _⟩ => i.elim0).trans
            (h.2.resolve_right fun ⟨i, _⟩ => i.elim0).symm, continuous_quot_lift _ continuous_fst⟩
      app_base _ := rfl
      app_structMap _ _ := Quot.ind fun _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ =>
    congrArg (Quot.mk _) (Prod.ext rfl (Subsingleton.elim _ _))

/-- For `m = 0` the comparison is the isomorphism of `Σ^0 E` with `E ∧ S^0`. -/
theorem comparison_zero :
    comparison E 0 = infiniteLoop.map ((shiftZeroIso E).hom ≫ (smashZeroIso E).hom) := by
  refine colimit.hom_ext fun r => (colimit.ι_desc (smashCocone E 0) r).trans (.trans ?_
    (ι_colimMap (loopSystemMap ((shiftZeroIso E).hom ≫ (smashZeroIso E).hom)) r).symm)
  refine map_ι_congr _ (Nat.zero_add r) _ _ fun γ z => ?_
  have key {a b : ℕ} (h : a = b) (x : E.space a) (v : Fin 0 → I) :
      castLevel (sphereSmash E 0) h (Quot.mk _ (x, v)) = Quot.mk _ (castLevel E h x, 0) := by
    subst h
    exact congrArg (Quot.mk _) (Prod.ext rfl (Subsingleton.elim _ _))
  exact key (Nat.zero_add r) _ _

end Published2.SphereSuspensionTests
