import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectionKinds
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.OvalDisc

/-!
# The curves across the holes bound meridian discs

## Main results

* `Canon.StandardSurface.exists_isMeridianDisc_arcCurve`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.StandardSurface

open RegularFunction

variable {g k : ℕ}

/-- The curve across a hole on a side of the axis bounds a meridian disc of the standard
collar. -/
theorem exists_isMeridianDisc_arcCurve (s : Bool) (hk : k < g) :
    ∃ d, IsMeridianDisc (StandardCollar.isBoundaryCollar g) (arcCurve g s hk) d := by
  refine (holeOval s hk).exists_isMeridianDisc ?_
  ext q
  cases s
  · constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨1 / 2 - t, (incl_arcCurve_eq_point_neg hk t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨1 / 2 - t, rfl⟩,
        (incl_arcCurve_eq_point_neg hk _).trans (by rw [sub_sub_cancel])⟩
  · constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, (incl_arcCurve_eq_point hk t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, incl_arcCurve_eq_point hk t⟩

end Canon.StandardSurface

end
