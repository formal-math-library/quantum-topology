import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.Links2.LittleCubes.Symmetry
import Canon.Published2.InfinityCat.RestrictAlgebras

/-!
# The reversal of algebras over the little cubes

A signed permutation of the coordinates acts on the ∞-operad `E_k` of little `k`-cubes, and so on
the `E_k`-algebras in an ∞-operad.

## Main definitions

* `Published2.LittleCubes.conjAlgebras ε σ q`: the action on the ∞-category of `E_k`-algebras in
  `q`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Limits

namespace Published2.LittleCubes

variable {k : ℕ} (ε : Fin k → ℤˣ) (σ : Equiv.Perm (Fin k))

private theorem isOperadMap_of_iso {O : SSet.{u}} {p : O ⟶ NFin.{u}} (e : O ≅ O)
    (h : e.hom ≫ p = p) : IsOperadMap p p e.hom := by
  refine ⟨h, fun x hx => ⟨?_, ?_⟩⟩
  · exact (congrArg NFin.IsInertEdge (congrArg (fun g : O ⟶ NFin => g.app _ x) h)).mpr hx.1
  · refine IsCoCartesianEdge.of_isPullback (t := e.inv) (g := 𝟙 _)
      (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, e.inv_comp_eq, h]⟩) ?_
    exact (congrArg (fun g : O ⟶ O => IsCoCartesianEdge p (g.app _ x)) e.hom_inv_id).mpr hx.2

private theorem isOperadMap_conj : IsOperadMap (LittleCubesOperad.liftProj.{u} k)
    (LittleCubesOperad.liftProj k) (SSet.uliftFunctor.map (conjOperad ε σ)) := by
  refine isOperadMap_of_iso (SSet.uliftFunctor.mapIso ⟨conjOperad ε σ, _,
    conjOperad_comp_inverse ε σ, inverse_comp_conjOperad ε σ⟩) ?_
  ext d x
  exact congrArg (fun g : LittleCubesOperad k ⟶ NFin => (g.app d x.down ⋙
    LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _)) (conjOperad_proj ε σ)

/-- The action of a signed permutation `t ↦ (ε_i t_{σ i})_i` of the coordinates on the algebras over
the little `k`-cubes in an ∞-operad `q : P ⟶ N(Fin_*)`, such as a symmetric monoidal ∞-category:
composition with its action `conjOperad ε σ` on the ∞-operad `E_k`, as a map of the ∞-category of
`E_k`-algebras to itself.  For the reflection of the last coordinate it is the reversal of
`E_k`-algebras.

See more: lurie-ha p.864 -/
noncomputable def conjAlgebras {P : SSet.{u}} (q : P ⟶ NFin.{u}) :
    (operadAlgebras (LittleCubesOperad.liftProj.{u} k) q : SSet.{u}) ⟶
      (operadAlgebras (LittleCubesOperad.liftProj.{u} k) q : SSet.{u}) :=
  restrictAlgebras (isOperadMap_conj ε σ) q

end Published2.LittleCubes
