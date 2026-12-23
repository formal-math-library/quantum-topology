import Canon.Tangle.Higher.BordColimit

/-!
# Stabilisation functors of the looped tangle categories

Looping the `(∞, n+k)`-category of framed `n`-dimensional tangles of codimension `k` as often as
its codimension gives an `(∞, n)`-category.  Crossing with a line raises the codimension by one,
and so defines functors between these categories, one for every `k`.

## Main definitions

* `HigherTangle.Tang.loopStabilisation n k`: the functor from codimension `k` to `k + 1`.

## Main statements

* `HigherTangle.Tang.mem_loopStabilisation_iff`: its effect on the manifolds, `W ↦ W × {0}`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherCat

/-- The stabilisation functor `σ_k`, from the `k`-fold loops of the framed `n`-dimensional tangles
of codimension `k` to the `(k + 1)`-fold loops of those of codimension `k + 1`: the restriction of
`Tang.stabilisationDelooped k n` to the levels of loops.

A tangle `W` in `ℝ^k` times a box of `ℝ^n` goes to `W × {0}` in `ℝ^(k+1)` times the box, and
each of its framing planes gains the line of the new coordinate.  With the framings read as
trivial tubular neighbourhoods this sends `ℝ^k × W ⊆ D` to `ℝ^(k+1) × W ⊆ ℝ × D`.  These are the
steps of the diagram `Tang.stabilisationSequence n` on the poset `ℕ`.

See more: ayala-francis-cobordism-hypothesis p.25
See more: ayala-francis-cobordism-hypothesis p.26
See more: ayala-francis-cobordism-hypothesis p.25
Convention: Tang^fr_{n⊂n+k} is read as the multisimplicial space `Tang 0 k n` pointed by empty tangles, Ω^k of it as its levels (1,…,1,•), and ℝ × − as putting in a last coordinate of ℝ^(k+1), as for the standard inclusion of ℝ^k; ℝ × ℝ^k and ℝ^k × ℝ are identified by moving the line to the end. -/
noncomputable def Tang.loopStabilisation (n k : ℕ) :
    (prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).op ⋙ Tang 0 k n ⟶
      (prependIndexFunctor (fun _ : Fin (k + 1) => ⦋1⦌) n).op ⋙ Tang 0 (k + 1) n :=
  underlyingStabilisation k n

/-- A point lies on the stabilised tangle exactly when its new coordinate vanishes and its old
coordinates give a point of the tangle. -/
theorem Tang.mem_loopStabilisation_iff {n k l : ℕ} {b : Fin n → SimplexCategory}
    (σ : TangSimplex 0 k n
      (fun i => ((prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).obj b i).len) l)
    (x : HigherBord.Total 0 (k + 1 + n) l) :
    x ∈ (show TangSimplex 0 (k + 1) n
        (fun i => ((prependIndexFunctor (fun _ : Fin (k + 1) => ⦋1⦌) n).obj b i).len) l from
      ((Tang.loopStabilisation n k).app (op b)).app (op ⦋l⦌) σ).M ↔
      dropNew x ∈ σ.M ∧ x.2.1 (newCoord k n) = 0 := by
  have key : ∀ (P : (Fin n → SimplexCategory) ⥤ (Fin (k + 1 + n) → SimplexCategory))
      (e : P = prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n ⋙ insertIndex k n),
      (show TangSimplex 0 (k + 1) n (fun i => (P.obj b i).len) l from
        ((Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin k => ⦋1⦌) n).op
            (Tang.stabilisationDelooped k n) ≫
          eqToHom (Y := P.op ⋙ Tang 0 (k + 1) n)
            (congrArg (fun Q => Functor.op Q ⋙ Tang 0 (k + 1) n) e.symm)).app (op b)).app
          (op ⦋l⦌) σ).M = insertSet σ.M := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    rfl
  unfold Tang.loopStabilisation
  exact (key _ (prependIndexFunctor_one_succ k n)).symm ▸ Iff.rfl

end HigherTangle
