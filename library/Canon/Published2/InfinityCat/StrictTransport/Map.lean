import Canon.Published2.InfinityCat.StrictTransport

/-!
# The action of a map of fibrations on strict transports

A map of coCartesian fibrations over the nerve of a category that preserves coCartesian edges acts
on the strict transports of the fibrations, by composition with coCartesian sections.

## Main definitions

* `Published2.strictTransportMap F w hF`: the natural transformation of strict transports.
-/

namespace Published2

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

variable {I : Type u} [Category.{u} I] {X Y : SSet.{u}} {p : X ⟶ nerve I} {q : Y ⟶ nerve I}

private theorem range_le_strictTransportObj (F : X ⟶ Y) (w : F ≫ q = p)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e)) (i : I) :
    Subcomplex.range ((strictTransportObj p i).ι ≫ (ihom (nerve (Under i))).map F ▷ Δ[0]) ≤
      strictTransportObj q i := by
  subst w
  rintro d _ ⟨x, rfl⟩
  refine ⟨?_, fun v e => ?_⟩
  · have h := x.2.1
    rw [Functor.map_comp] at h
    exact h
  · change IsCoCartesianEdge q (((homVertexEquiv _ Y).symm (((ihom _).obj Y).map _
      (((ihom _).map F).app d ((fst _ Δ[0]).app d x.1)))).app _ e)
    rw [← NatTrans.naturality_apply]
    exact hF _ (x.2.2 v e)

/-- The natural transformation of strict transports that a map `F` of coCartesian fibrations over
`N(I)` induces if it sends coCartesian edges to coCartesian edges: at `i` it composes the
coCartesian sections under `i` with `F`.

See more: Lurie, Kerodon, Section 5.3.1
Convention: `p` and `q` are any maps, while in the source they are coCartesian fibrations. -/
def strictTransportMap (F : X ⟶ Y) (w : F ≫ q = p)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e)) :
    strictTransport p ⟶ strictTransport q where
  app i := Subcomplex.lift ((strictTransportObj p i).ι ≫ (ihom _).map F ▷ Δ[0])
    (range_le_strictTransportObj F w hF i)
  naturality _ _ _ := rfl

end

end Published2
