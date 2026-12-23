import Canon.Other.Proofs.Skein.IntervalBundle

/-!
# The product interval bundle

The thickened surface with its projection and the middle height is an interval bundle with zero
section.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F]

/-- The product of a surface with the interval is an interval bundle with zero section at the
middle height. -/
theorem isIntervalBundleWithZeroSection_prod :
    IsIntervalBundleWithZeroSection I (I.prod 𝓘(ℝ)) (Prod.fst : F × openUnitInterval → F)
      fun x => (x, middleHeight) :=
  ⟨contMDiff_fst, contMDiff_id.prodMk contMDiff_const, fun _ => rfl, fun _ =>
    ⟨⊤,
      { toFun := fun x => (⟨x.1.1, trivial⟩, x.1.2)
        invFun := fun y => ⟨((y.1 : F), y.2), trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        contMDiff_toFun :=
          ((ContMDiff.subtypeVal_comp_iff (⊤ : TopologicalSpace.Opens F) _).1
            (contMDiff_fst.comp contMDiff_subtype_val)).prodMk
            (contMDiff_snd.comp contMDiff_subtype_val)
        contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
          ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd) },
      trivial, fun _ => rfl, fun _ _ => rfl⟩⟩

end Canon

end
