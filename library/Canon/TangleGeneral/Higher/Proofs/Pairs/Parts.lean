import Canon.TangleGeneral.Higher.Proofs.Pairs.CubeCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.Cylinder
import Canon.TangleGeneral.Higher.Proofs.Pairs.TwoEnds

/-!
# Widening steps of pairs

A step of pairs followed by a local map is a step of pairs; so a step into a subdiagram widens
along a local inclusion.

## Main results

* `TangleGeneral.Local.IsPairAttached.comp_isLocal`, `IsPairAttached.homOfLE_trans`: **widening.**
-/

open CategoryTheory

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {O L B X Y Y' : Diagram N} {w : O ⟶ X} {inc : X ⟶ Y}

/-- A step of pairs followed by a local map is one. -/
theorem IsPairAttached.comp_isLocal {l : O ⟶ L} {b : L ⟶ B} (h : IsPairAttached w l b inc)
    {q : Y ⟶ Y'} (hq : IsLocal q) : IsPairAttached w l b (inc ≫ q) := by
  obtain ⟨P, Q, X', R, Z, a, w', b', w'', e, j, c, d, f, hP, hQ, he, hj, hk, hk', hY, hf, hd,
    rfl⟩ := h
  exact ⟨P, Q, X', R, Z, a, w', b', w'', e, j, c, d, f ≫ q, hP, hQ, he, hj, hk, hk', hY,
    hf.comp hq, hd, (Category.assoc _ _ _).symm⟩

/-- A step of pairs into a subdiagram including locally in another is one into that one. -/
theorem IsPairAttached.homOfLE_trans {F : Diagram N} {U V W : Sub F} {w : O ⟶ U.toDiagram}
    {l : O ⟶ L} {b : L ⟶ B} {h : U ≤ V} {h' : V ≤ W}
    (hp : IsPairAttached w l b (Sub.homOfLE h)) (hl : IsLocal (Sub.homOfLE h')) :
    IsPairAttached w l b (Sub.homOfLE (h.trans h')) :=
  Sub.homOfLE_comp h h' ▸ hp.comp_isLocal hl

end TangleGeneral.Local
