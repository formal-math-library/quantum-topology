/-
The twisted arrows of the opposite of a simplicial set.
-/
import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow

/-!
# The twisted arrows of the opposite

An arrow of the opposite of `X` is an arrow of `X` read backwards, and a factorisation of one arrow
around another is read backwards as well.  So `X` and its opposite have the same twisted arrows.

## Main definitions

* `Published2.TwistedArrow.opIso`: the isomorphism between the twisted arrows of the opposite of a
  simplicial set and those of the simplicial set.
-/

open CategoryTheory Simplicial SimplexCategory AugmentedSimplexCategory

namespace Published2.TwistedArrow

universe u

/-- Reversing the order of `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` exchanges its two halves. -/
private theorem rev_map_inl' (n : SimplexCategory) : rev.map (inl' n n) = inr' n n := by
  ext i : 3
  refine (congrArg Fin.rev (inl'_eval n n i.rev)).trans
    (Eq.trans (Fin.ext ?_) (inr'_eval n n i).symm)
  simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, len_mk]
  omega

/-- Reversing the orders of `⦋m⦌ᵒᵖ ⋆ ⦋m⦌` and `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` does not change the map `fᵒᵖ ⋆ f`. -/
private theorem rev_map_edgewise_map {m n : SimplexCategory} (f : m ⟶ n) :
    rev.map (edgewise.map f) = edgewise.map f := by
  let l (k : SimplexCategory) : rev.obj k ⟶ edgewise.obj k := inl' k k
  let r (k : SimplexCategory) : k ⟶ edgewise.obj k := inr' k k
  have hl : l m ≫ edgewise.map f = rev.map f ≫ l n := congrArg WithInitial.down
    (inl_comp_tensorHom (show WithInitial.of (rev.obj m) ⟶ .of (rev.obj n) from rev.map f)
      (show WithInitial.of m ⟶ .of n from f))
  have hr : r m ≫ edgewise.map f = f ≫ r n := congrArg WithInitial.down
    (inr_comp_tensorHom (show WithInitial.of (rev.obj m) ⟶ .of (rev.obj n) from rev.map f)
      (show WithInitial.of m ⟶ .of n from f))
  have hlr (k : SimplexCategory) : rev.map (l k) = r k := rev_map_inl' k
  have hrl (k : SimplexCategory) : rev.map (r k) = l k := by rw [← hlr, rev_map_rev_map]
  refine tensorObj_hom_ext (x := .of m) (y := .of m) (z := .of (edgewise.obj n)) _ _ ?_ ?_
  · change l m ≫ rev.map (edgewise.map f) = l m ≫ edgewise.map f
    calc l m ≫ rev.map (edgewise.map f) = rev.map (r m ≫ edgewise.map f) := by
          rw [rev.map_comp, hrl]; rfl
      _ = l m ≫ edgewise.map f := by rw [hr, rev.map_comp, hrl, hl]
  · change r m ≫ rev.map (edgewise.map f) = r m ≫ edgewise.map f
    calc r m ≫ rev.map (edgewise.map f) = rev.map (l m ≫ edgewise.map f) := by
          rw [rev.map_comp, hlr]; rfl
      _ = r m ≫ edgewise.map f := by rw [hl, rev.map_comp, hlr, rev_map_rev_map, hr]

/-- The isomorphism between the edgewise subdivision (the twisted arrows) of the opposite of a
simplicial set `X` and that of `X`, natural in `X`.  On both sides an `n`-simplex is a simplex of
`X` of dimension `2 n + 1`, and the isomorphism takes it to itself.

See more: standard textbooks -/
def opIso : SSet.opFunctor.{u} ⋙ SSet.edgewiseSubdivision ≅ SSet.edgewiseSubdivision :=
  NatIso.ofComponents fun X => NatIso.ofComponents (fun _ => SSet.opObjEquiv.toIso) fun f => by
    ext x
    exact congrArg (fun g => X.map (Quiver.Hom.op g) x) (rev_map_edgewise_map f.unop)

end Published2.TwistedArrow
