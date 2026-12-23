import Canon.Topology.Knot.Khovanov.Lee

open scoped TensorProduct DirectSum

noncomputable section

namespace Khovanov

namespace Lee

variable {D : PlaneDiagram}

/-- Lee's quantum grading on the unshifted chain group `C̄^i(D) = ⊕_{|J|=i} M_J(D){−i}` of the
cube of resolutions `Q` of the oriented diagram `D`. Its degree-`j` part is the sum over the
vertices `J` with `|J| = i` of the image, under the inclusion `DirectSum.lof` of the summand, of
`M_J(D){−i}_j = M_J(D)_{j−i}`: the span of the pure tensors of `v₊ = 1` (degree `1`) and
`v₋ = x` (degree `−1`) over the components of `D(J)` whose degrees add up to `j − i`.
The grading shift follows Lee's convention (§2.1.5, p. 5): `{−i}` moves the degree-`p` part to
degree `p + i`, read as printed (an element of degree `p` in `M_J(D)` has degree `p + i`).
The grading reads only the resolutions `Q.res`, not the edge maps.
Not claimed: that `d` preserves it (Lee asserts this), nor that the parts of the several `j`
span `C̄^i(D)` or are independent.
See more: Lee, An endomorphism of the Khovanov invariant, §2.1.5, unnumbered, p. 5.
Catalogue: qt-def-lee-unshifted-quantum-grading -/
def barQGrading (Q : D.ResolutionCube) (i j : ℤ) : Submodule ℚ (ChainGroup ℚ Q.res 0 i) :=
  ⨆ J : Vertex D.crossingFinset 0 i,
    (tensorGrading ℚ (ConnectedComponents (Q.res J.1)) (j + -i)).map
      (DirectSum.lof ℚ _ (fun J => CubeModule ℚ Q.res J.1) J)

end Lee

namespace PlaneDiagram.KhovanovCube

variable {D : PlaneDiagram} (Q : D.KhovanovCube ℚ)

/-- Lee's quantum grading on the chain group `C^i(D) = (L.orientedComplex D.crossingUnit).X i`
of Lee's complex `CKh′(D)`, by the printed rule `C^{i,j}(D) = C̄^{i+x(D), j+2x(D)−y(D)}(D)`
(§2.1.5, p. 5). It is the part
`Lee.barQGrading Q.cube (i + n₋) (j + 2n₋ − n₊)` of `C̄^{i+n₋}(D)`, carried to `C^i(D)` along the
reindexing of vertices `{J | |J| − 0 = i + n₋} ≃ {J | |J| − n₋ = i}`
(`DirectSum.lequivCongrLeft` over `Equiv.subtypeEquivRight`), the identity on each `M_J(D)`.
Here `x(D) = n₋` and `y(D) = n₊` count the crossings `x` of `D` with `D.crossingUnit x = -1` and
`= 1`, as `Khovanov.qGrading` counts them; Lee's positive crossing sign `+` is the library's
sign `1`. The Lee cube `L` enters only through the chain group
`(L.orientedComplex D.crossingUnit).X i`, which is the same for every `L`.
See more: Lee, An endomorphism of the Khovanov invariant, §2.1.5, unnumbered, p. 5.
Catalogue: qt-def-lee-quantum-grading -/
def leeQGrading (L : Lee.LeeCube Q.cubeComplex) (i j : ℤ) :
    Submodule ℚ ((L.orientedComplex D.crossingUnit).X i) :=
  (Lee.barQGrading Q.cube (i + (Finset.univ.filter fun x => D.crossingUnit x = -1).card)
      (j + 2 * (Finset.univ.filter fun x => D.crossingUnit x = -1).card -
        (Finset.univ.filter fun x => D.crossingUnit x = 1).card)).map
    (DirectSum.lequivCongrLeft ℚ
      (M := fun J : Vertex D.crossingFinset
        (0 : ℤ) (i + (Finset.univ.filter fun x => D.crossingUnit x = -1).card) =>
          CubeModule ℚ Q.cube.res J.1)
      (Equiv.subtypeEquivRight fun _ => ⟨fun _ => by omega, fun _ => by omega⟩ :
        Vertex D.crossingFinset 0 (i + (Finset.univ.filter fun x => D.crossingUnit x = -1).card) ≃
          Vertex D.crossingFinset (Finset.univ.filter fun x => D.crossingUnit x = -1).card i)
      ).toLinearMap

end PlaneDiagram.KhovanovCube

end Khovanov
