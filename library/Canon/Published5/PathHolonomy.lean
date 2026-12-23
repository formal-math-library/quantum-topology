/-
The holonomy of the formal Knizhnik–Zamolodchikov connection along a path.
-/
import Canon.KZ.Holonomy
import Canon.StrandChord.Completion

/-!
# The holonomy of the Knizhnik–Zamolodchikov connection along a path

On the space `X` of the configurations `z = (z_1, …, z_n)` of `n` distinct points of the plane the
formal Knizhnik–Zamolodchikov equation is `dI = ω · I`, where
`ω = (2πi)⁻¹ ∑_{j < k} u_jk d log (z_j - z_k)` and `u_jk` is the diagram with one chord, which
joins the strands `j` and `k`. Its solutions along a path in `X` are given by iterated integrals of
`ω`, and the holonomy of the path is the value at its end of the solution that starts with `1`.

## Main definitions

* `Published5.pathHolonomy n c`: the holonomy along the path `c`, a series of chord diagrams on
  `n` strands.
-/

namespace Published5

open StrandChord

/-- The **holonomy of the formal Knizhnik–Zamolodchikov connection** along the path `c`, defined on
`[0, 1]`, of configurations of `n` distinct points of the plane, in the completed algebra of chord
diagrams on `n` strands. It is the series

`1 + ∑_{m ≥ 1} ∫_{0 < t_m < ⋯ < t_1 < 1} ω(t_1) ω(t_2) ⋯ ω(t_m)`,

where `ω(t)` is the value of `ω = (2πi)⁻¹ ∑_{j < k} u_jk d log (z_j - z_k)` on the velocity of `c`
at the time `t`. Later times stand on the left, so each term is one of the series of iterated
integrals `KZ.seriesTerm` in the opposite algebra.

See more: cdm-vassiliev-book p.278
See more: cdm-vassiliev-book p.279
Convention: the values are in the algebra of all chord diagrams on `n` strands, like the Kontsevich integral of a braid, with which the source identifies this series; meant for piecewise smooth paths of distinct points; outside the source's domain a missing velocity and a quotient by `0` are read as `0`. -/
noncomputable def pathHolonomy (n : ℕ) (c : ℝ → Fin n → ℂ) : CompletedChordAlgebra ℂ (Fin n) :=
  ⟨PowerSeries.mk fun m => MulOpposite.unop (KZ.seriesTerm (KZ.pullbackCoeff n c)
      (fun p => MulOpposite.op (ChordAlgebra.of ℂ (Fin n) (Diagram.chord p.1.1 p.1.2))) 0 1 m),
    fun m => by
      rw [PowerSeries.coeff_mk, KZ.seriesTerm, Finset.unop_sum]
      refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
      have h := SetLike.list_prod_map_mem_graded (A := ChordAlgebra.degreePart ℂ (Fin n))
        (List.finRange m).reverse (fun _ => 1)
        (fun i => ChordAlgebra.of ℂ (Fin n) (Diagram.chord (v i).1.1 (v i).1.2))
        fun _ _ => ChordAlgebra.of_chord_mem_degreePart ℂ _ _
      simpa [List.ofFn_eq_map, MulOpposite.unop_list_prod, Function.comp_def] using h⟩

end Published5
