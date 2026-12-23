import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra

/-!
# Composition of maps of marked simplicial sets

For simplicial sets `A`, `C` over `S` with marked edges, `Map♭_S(A, C)` is the simplicial set
`SSet.edgePreservingFunctors` of the maps over `S` that send marked edges to marked edges.  A map
`C ⟶ D` over `S` that sends marked edges to marked edges acts on it by composition.

If `A = S`, a set `E` of edges of `S` is marked, and the coCartesian edges are marked in two
coCartesian fibrations `C` and `D` over `S`, then this is the action on the sections that invert
`E`.

## Main definitions

* `Published2.markedPostcomp`: the map `Map♭_S(A, C) ⟶ Map♭_S(A, D)`.
-/

namespace Published2

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet Simplicial
  Opposite

noncomputable section

variable {A C D S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} {r : D ⟶ S}

private theorem fst_map_map {g : C ⟶ D} (hg : g ≫ r = q) (v : ((ihom A).obj S) _⦋0⦌) :
    (pullback.fst ((ihom A).map q) (SSet.const v : Δ[0] ⟶ _) ≫ (ihom A).map g) ≫ (ihom A).map r =
      pullback.snd _ _ ≫ SSet.const v := by
  rw [Category.assoc, ← Functor.map_comp, hg, pullback.condition]

private theorem homOfVertex_map (g : C ⟶ D) (w : ((ihom A).obj C) _⦋0⦌) :
    homOfVertex (((ihom A).map g).app _ w) = homOfVertex w ≫ g := by
  have h : yonedaEquiv.symm (((ihom A).map g).app _ w) = yonedaEquiv.symm w ≫ (ihom A).map g := by
    rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [homOfVertex, h, uncurry_natural_right, homOfVertex, Category.assoc]

/-- Composition with a map `g : C ⟶ D` over `S` that sends the marked edges of `C` to marked edges
of `D`, as a map `Map♭_S(A, C) ⟶ Map♭_S(A, D)` of the simplicial sets of the maps over `S` that send
marked edges to marked edges.

See more: lurie-htt p.172
Convention: the marked edges are any sets of edges; they need not contain the degenerate ones. -/
def markedPostcomp (IA : A _⦋1⦌ → Prop) {IC : C _⦋1⦌ → Prop} {ID : D _⦋1⦌ → Prop} (g : C ⟶ D)
    (hg : g ≫ r = q) (hm : ∀ e, IC e → ID (g.app _ e)) :
    (edgePreservingFunctors f q IA IC : SSet.{u}) ⟶ (edgePreservingFunctors f r IA ID : SSet.{u}) :=
  Subcomplex.lift ((edgePreservingFunctors f q IA IC).ι ≫
    pullback.lift (pullback.fst _ _ ≫ (ihom A).map g) (pullback.snd _ _) (fst_map_map hg _)) <| by
    refine le_sSup ?_
    rintro _ ⟨⟨v, _, ⟨B, hB, rfl⟩, hv⟩, rfl⟩ e he
    refine (congrArg ID ?_).mp (hm _ (hB v hv e he))
    have h := congrArg (fun F => homOfVertex (F.app (op ⦋0⦌) v))
      (pullback.lift_fst _ _ (fst_map_map hg (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
    exact congrArg (fun F : A ⟶ D => F.app _ e) (h.trans (homOfVertex_map g _)).symm

end

end Published2
