import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ReducedSpanning
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.ToStated
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SimpleNormal
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcRemoval

/-!
# A returning arc makes the stated class of a link vanish

A returning arc is a trivial arc of its diagram, and it is removed at the cost of a factor that is
zero when its two signs agree. As all signs of a link are `+`, the stated class of a link with a
returning arc is zero.

## Main results

* `Canon.MarkedSurface.HasReturningArc.stated_mk_eq_zero`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.Skein MulOpposite

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R]

/-- **The stated class of a link with a returning arc is zero.** -/
theorem HasReturningArc.stated_mk_eq_zero {u : Rˣ} {α : StatedTangle S.punctured}
    (h : HasReturningArc α) (hl : S.IsLink α) :
    StatedSkeinAlgebra.mk S.puncturedOrientation u α =
      (0 : StatedSkeinAlgebra S.puncturedOrientation u) := by
  obtain ⟨hd, hp, i, e, he, hup, hlow, hm, hover⟩ := h
  have hi : α.toTangle.IsTrivialArc i :=
    Tangle.isTrivialArc_of_halfDisc hd he hup hlow hm hover
  have hmc : HasMarkedCircle (α.endPoint (i, false)).proj.1 := hl.2 _
  obtain ⟨H, hH, -, hH1, hHe, hav⟩ := id hi
  have hE := hHe 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨f, hf, hHf, -, harc⟩ :=
    StatedSkeinAlgebra.exists_edgeChart_of_isTrivialArc hmc hH hH1 hE.1 hav
  obtain ⟨g, hg, c, -, hmk, hc⟩ := StatedSkeinAlgebra.exists_smul_of_isTrivialArc (u := u) hd hi
    hmc fun s hs hse => StatedSkeinAlgebra.height_notMem_uIcc_of_isPositivelyOrdered hf hp
      (hE.1 ▸ hHf 0 (left_mem_Icc.2 zero_le_one)) (hE.2 ▸ hHf 1 (right_mem_Icc.2 zero_le_one))
      (harc s.1 hs _ (endTime_mem s.2)) hmc hse
  rw [hmk, hc (by rw [hl.1, hl.1]), zero_smul]

end Canon.MarkedSurface

end
