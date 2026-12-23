import Canon.Topology.Knot.Diagram.Basic

namespace KnotDiagram

variable (D : KnotDiagram)

/-- The positive crossing of the dictionary: if the over-strand at `z = e^{it}` has velocity
`(1, 1)` and the under-strand through the same point, at `e^{is}`, has velocity `(-1, 1)`, then
`z` is a crossing of sign `1` (right-handed, the plane seen from the over side).
Catalogue: qt-def-sign-of-a-crossing. -/
theorem hasCrossingSign_one_of_velocity_eq {z : Circle} {t s : ℝ} (hz : z ∈ D.over)
    (ht : Circle.exp t = z) (hs : Circle.exp s ≠ z) (he : D.toFun (Circle.exp s) = D.toFun z)
    (hvt : D.velocity t = (1, 1)) (hvs : D.velocity s = (-1, 1)) :
    D.HasCrossingSign z 1 :=
  ⟨hz, t, s, ht, hs, he, by rw [hvt, hvs]; exact sign_pos (by norm_num)⟩

/-- The positive crossing of the dictionary up to speed: over-strand velocity `a • (1, 1)` and
under-strand velocity `b • (-1, 1)` with `a, b > 0` give a crossing of sign `1`.
Catalogue: qt-def-sign-of-a-crossing. -/
theorem hasCrossingSign_one_of_velocity_smul {z : Circle} {t s a b : ℝ} (hz : z ∈ D.over)
    (ht : Circle.exp t = z) (hs : Circle.exp s ≠ z) (he : D.toFun (Circle.exp s) = D.toFun z)
    (ha : 0 < a) (hb : 0 < b) (hvt : D.velocity t = (a, a)) (hvs : D.velocity s = (-b, b)) :
    D.HasCrossingSign z 1 :=
  ⟨hz, t, s, ht, hs, he, by rw [hvt, hvs]; exact sign_pos (by nlinarith [mul_pos ha hb])⟩

/-- The mirror crossing of the dictionary: over-strand velocity `(1, 1)` and under-strand
velocity `(1, -1)` give a crossing of sign `-1` (left-handed).
Catalogue: qt-def-sign-of-a-crossing. -/
theorem hasCrossingSign_neg_one_of_velocity_eq {z : Circle} {t s : ℝ} (hz : z ∈ D.over)
    (ht : Circle.exp t = z) (hs : Circle.exp s ≠ z) (he : D.toFun (Circle.exp s) = D.toFun z)
    (hvt : D.velocity t = (1, 1)) (hvs : D.velocity s = (1, -1)) :
    D.HasCrossingSign z (-1) :=
  ⟨hz, t, s, ht, hs, he, by rw [hvt, hvs]; exact sign_neg (by norm_num)⟩

end KnotDiagram

namespace LinkDiagram

variable {n : ℕ} (L : LinkDiagram n)

/-- The positive crossing of the dictionary for link diagrams: if the over-strand at `p`, on
component `p.1` at `e^{it} = p.2`, has velocity `(1, 1)` and the under-strand through the same
point, on component `j` at `e^{is}`, has velocity `(-1, 1)`, then `p` is a crossing of sign `1`.
Catalogue: qt-def-sign-of-a-crossing. -/
theorem hasCrossingSign_one_of_velocity_eq {p : Fin n × Circle} {j : Fin n} {t s : ℝ}
    (hp : p ∈ L.over) (ht : Circle.exp t = p.2) (hs : (j, Circle.exp s) ≠ p)
    (he : L.toFun (j, Circle.exp s) = L.toFun p)
    (hvt : L.velocity p.1 t = (1, 1)) (hvs : L.velocity j s = (-1, 1)) :
    L.HasCrossingSign p 1 :=
  ⟨hp, j, t, s, ht, hs, he, by rw [hvt, hvs]; exact sign_pos (by norm_num)⟩

/-- The positive crossing of the dictionary for link diagrams up to speed: over-strand velocity
`a • (1, 1)` and under-strand velocity `b • (-1, 1)` with `a, b > 0` give a crossing of sign `1`.
Catalogue: qt-def-sign-of-a-crossing. -/
theorem hasCrossingSign_one_of_velocity_smul {p : Fin n × Circle} {j : Fin n} {t s a b : ℝ}
    (hp : p ∈ L.over) (ht : Circle.exp t = p.2) (hs : (j, Circle.exp s) ≠ p)
    (he : L.toFun (j, Circle.exp s) = L.toFun p) (ha : 0 < a) (hb : 0 < b)
    (hvt : L.velocity p.1 t = (a, a)) (hvs : L.velocity j s = (-b, b)) :
    L.HasCrossingSign p 1 :=
  ⟨hp, j, t, s, ht, hs, he, by rw [hvt, hvs]; exact sign_pos (by nlinarith [mul_pos ha hb])⟩

/-- The mirror crossing of the dictionary for link diagrams: over-strand velocity `(1, 1)` and
under-strand velocity `(1, -1)` give a crossing of sign `-1` (left-handed).
Catalogue: qt-def-sign-of-a-crossing. -/
theorem hasCrossingSign_neg_one_of_velocity_eq {p : Fin n × Circle} {j : Fin n} {t s : ℝ}
    (hp : p ∈ L.over) (ht : Circle.exp t = p.2) (hs : (j, Circle.exp s) ≠ p)
    (he : L.toFun (j, Circle.exp s) = L.toFun p)
    (hvt : L.velocity p.1 t = (1, 1)) (hvs : L.velocity j s = (1, -1)) :
    L.HasCrossingSign p (-1) :=
  ⟨hp, j, t, s, ht, hs, he, by rw [hvt, hvs]; exact sign_neg (by norm_num)⟩

end LinkDiagram
