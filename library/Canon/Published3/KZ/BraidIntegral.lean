import Canon.KZ.Holonomy
import Canon.Lemmas.StrandChord.FourTerm

/-!
# The Kontsevich integral of a braid

A braid on `n` strands is a path `c` of `n` distinct points of the plane. Its Kontsevich integral is
the monodromy of the formal Knizhnik–Zamolodchikov equation along `c`, a series of chord diagrams on
the strands.

## Main definitions

* `Published3.pairingDiagram P`: the chord diagram of a pairing `P`.
* `Published3.braidIntegral c`: the Kontsevich integral of the braid `c`.
-/

namespace Published3

open StrandChord

variable {n : ℕ}

/-- The chord diagram `D_P` of a pairing `P`, which names a pair of strands on each of `m` levels:
on every level a horizontal chord joins the two strands of the pair. The levels are numbered from
the lowest one. -/
def pairingDiagram {m : ℕ} (P : Fin m → {p : Fin n × Fin n // p.1 < p.2}) : Diagram (Fin n) :=
  (List.ofFn fun j => Diagram.chord (P j).1.1 (P j).1.2).reverse.prod

/-- The diagram of a pairing on `m` levels has `m` chords. -/
theorem degree_pairingDiagram {m : ℕ} (P : Fin m → {p : Fin n × Fin n // p.1 < p.2}) :
    (pairingDiagram P).degree = m := by
  have h : ∀ l : List (Diagram (Fin n)), (∀ D ∈ l, D.degree = 1) → l.prod.degree = l.length := by
    intro l
    induction l with
    | nil => exact fun _ => Diagram.degree_one
    | cons D l ih =>
      intro hl
      rw [List.prod_cons, Diagram.degree_mul, hl D List.mem_cons_self,
        ih fun E hE => hl E (List.mem_cons_of_mem D hE), List.length_cons, add_comm]
  rw [pairingDiagram, h, List.length_reverse, List.length_ofFn]
  intro D hD
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hD)
  exact Diagram.degree_chord _ _

/-- The **Kontsevich integral of a braid** on `n` strands, given as a path `c` of `n` distinct
points of the plane for the times in `[0, 1]`. It is the series of chord diagrams on the strands
whose term of degree `m` is
`(2πi)^(-m) ∫_{0 < t_1 < ⋯ < t_m < 1} ∑_P D_P ∏_j (dz_j - dz_j') / (z_j - z_j')`. Here the pairing
`P` chooses for every `j` two of the points at the time `t_j`, and `z_j`, `z_j'` are their
positions. This is the monodromy along `c` of the formal Knizhnik–Zamolodchikov equation
`dI = (2πi)⁻¹ ∑_{j < k} u_jk (dz_j - dz_k) / (z_j - z_k) I`, where `u_jk` is the diagram with one
chord, joining the strands `j` and `k`.

See more: cdm-vassiliev-book p.279
Convention: time runs upwards and a chord of a later time is above those of earlier ones, so it is the left factor; a strand keeps the number of its point, counted from 0; the series is taken in the algebra of all chord diagrams on the strands; meant for piecewise smooth paths of distinct points, closed or not. -/
noncomputable def braidIntegral (c : ℝ → Fin n → ℂ) : CompletedChordAlgebra ℂ (Fin n) :=
  ⟨PowerSeries.mk fun m => ∑ P : Fin m → {p : Fin n × Fin n // p.1 < p.2},
      KZ.iteratedIntegral m (fun j => KZ.pullbackCoeff n c (P j)) 0 1 •
        ChordAlgebra.of ℂ (Fin n) (pairingDiagram P),
    fun m => by
      rw [PowerSeries.coeff_mk]
      exact Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, degree_pairingDiagram P, rfl⟩)⟩

end Published3
