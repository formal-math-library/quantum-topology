/-
The caps that join an even number of points in pairs of neighbours, as in a plat closure.
-/
import Canon.TemperleyLieb.Diagram

namespace Published3.TemperleyLieb

open TemperleyLiebB

/-- The Temperley–Lieb diagram of `n` caps side by side: it has `2 * n` points on the bottom and none
on the top, and joins every bottom point `2 * i` to its right neighbour `2 * i + 1`. The plat closure
of a braid or of a diagram with `2 * n` strands is formed with this diagram, which closes the upper
ends, and with the reflected diagram, which closes the lower ends.

Original citation: Kassel, Turaev, Braid Groups.
See more: Aharonov, Jones, Landau, A Polynomial Quantum Algorithm for Approximating the Jones
Polynomial, arXiv:quant-ph/0511096, Definition 2.7; Riche, Lectures on modular representation theory
of reductive algebraic groups, Remark 2.9
See more: aharonov-jones-landau p.8
Convention: the points are numbered from `0`. -/
def platCaps (n : ℕ) : Diagram (2 * n) 0 where
  val := Sum.map (fun i => ⟨if (i : ℕ) % 2 = 0 then i + 1 else i - 1, by split_ifs <;> omega⟩) id
  property := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i)
      · simp only [Sum.map_inl, Sum.inl.injEq, Fin.ext_iff]
        split_ifs <;> omega
      · exact i.elim0
    · rintro (i | i)
      · simp only [Sum.map_inl, ne_eq, Sum.inl.injEq, Fin.ext_iff]
        split_ifs <;> omega
      · exact i.elim0
    · rintro (i | i) (j | j)
      · simp only [Sum.map_inl, boundaryPos]
        split_ifs <;> omega
      all_goals first | exact i.elim0 | exact j.elim0

end Published3.TemperleyLieb
