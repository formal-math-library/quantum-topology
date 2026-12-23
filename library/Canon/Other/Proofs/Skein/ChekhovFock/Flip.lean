import Canon.Other.Proofs.Skein.BasedQuantumTorus.FractionRing
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra

/-!
# Coordinate change along a diagonal exchange

The rule by which the Chekhov–Fock coordinate changes act on generators when one edge of a
triangulation is exchanged: one formula for each way in which the sides of the square can coincide.
-/

namespace Canon.TriangleGluing

open BasedQuantumTorus

variable {E E' F F' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {R : Type*} [CommRing R] [IsDomain R]

/--
The skew field of fractions of the Chekhov–Fock algebra on all edges of a triangulation.


-/
noncomputable abbrev ChekhovFockField (G : TriangleGluing E F) (q : Rˣ) :=
  FractionRing q G.skewAdjacency

noncomputable instance (G : TriangleGluing E F) (q : Rˣ) : DivisionRing (G.ChekhovFockField q) :=
  inferInstanceAs (DivisionRing (FractionRing _ G.skewAdjacency))

noncomputable instance (G : TriangleGluing E F) (q : Rˣ) : Algebra R (G.ChekhovFockField q) :=
  inferInstanceAs (Algebra R (FractionRing _ G.skewAdjacency))

/--
The generator `X_a` of an edge in the skew field of fractions of the Chekhov–Fock algebra: the
monomial with exponent one at `a` and zero at every other edge.


-/
noncomputable def fractionGen (G : TriangleGluing E F) (q : Rˣ) (a : E) :
    G.ChekhovFockField q :=
  toFractionRing _ _ (gen _ _ a)

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- The gluing `G` with its edges renamed by `e`. -/
def relabel (G : TriangleGluing E F) (e : E ≃ E') : TriangleGluing E' F where
  side f n := e (G.side f n)
  ncard_incidences x := by
    have h : {p : F × Fin 3 | e (G.side p.1 p.2) = x} =
        {p : F × Fin 3 | G.side p.1 p.2 = e.symm x} := by
      ext p
      exact e.eq_symm_apply.symm
    rw [h]
    exact G.ncard_incidences _

/--
`IsDiagonalExchangeMap G G' q e i Φ`: `G'`, its edges named by `e` as those of `G`, is the diagonal
exchange of `G` at `i`, and the map `Φ` from the skew field of `G'` to that of `G` obeys the
Chekhov–Fock rule for this exchange. For every labelling of the square at `i` by sides
`j, k, l, m`, met clockwise with the diagonal from corner `jk` to corner `lm`, `X_i` goes to its
inverse, edges off the square are fixed, and the sides follow the formulas of the eight cases:
1, all four distinct; 2, `j = l`, `k ≠ m`; 2′, `k = m`, `j ≠ l`; 3, `j = k`, `l ≠ m`;
3′, `j = m`, `k ≠ l`; 4, `j = l`, `k = m`; 5, `j = k`, `l = m`; 5′, `j = m`, `k = l`. These are all
cases, as with `(j, k, l, m)` also `(l, m, j, k)` labels the square.




-/
def IsDiagonalExchangeMap (G : TriangleGluing E F) (G' : TriangleGluing E' F') (q : Rˣ)
    (e : E' ≃ E) (i : E)
    (Φ : G'.ChekhovFockField q →ₐ[R] G.ChekhovFockField q) : Prop :=
  G.IsFlip (G'.relabel e) i ∧ ∀ j k l m, G.IsSquare i j k l m →
    let x := G.fractionGen q
    let y := fun a => Φ (G'.fractionGen q (e.symm a))
    y i = (x i)⁻¹ ∧
    (∀ h, h ≠ i → h ≠ j → h ≠ k → h ≠ l → h ≠ m → y h = x h) ∧
    (j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m → l ≠ m →
      y j = (1 + (q : R) • x i) * x j ∧ y k = (1 + (q : R) • (x i)⁻¹)⁻¹ * x k ∧
      y l = (1 + (q : R) • x i) * x l ∧ y m = (1 + (q : R) • (x i)⁻¹)⁻¹ * x m) ∧
    (j = l → k ≠ m →
      y j = (1 + (q : R) • x i) * (1 + (q : R) ^ 3 • x i) * x j ∧
      y k = (1 + (q : R) • (x i)⁻¹)⁻¹ * x k ∧ y m = (1 + (q : R) • (x i)⁻¹)⁻¹ * x m) ∧
    (j = k → l ≠ m →
      y j = x i * x j ∧ y l = (1 + (q : R) • x i) * x l ∧
      y m = (1 + (q : R) • (x i)⁻¹)⁻¹ * x m) ∧
    (j = l → k = m →
      y j = (1 + (q : R) • x i) * (1 + (q : R) ^ 3 • x i) * x j ∧
      y k = (1 + (q : R) • (x i)⁻¹)⁻¹ * (1 + (q : R) ^ 3 • (x i)⁻¹)⁻¹ * x k) ∧
    (j = k → l = m → y j = x i * x j ∧ y l = x i * x l) ∧
    (k = m → j ≠ l →
      y j = (1 + (q : R) • x i) * x j ∧ y l = (1 + (q : R) • x i) * x l ∧
      y k = (1 + (q : R) • (x i)⁻¹)⁻¹ * (1 + (q : R) ^ 3 • (x i)⁻¹)⁻¹ * x k) ∧
    (j = m → k ≠ l →
      y j = x i * x j ∧ y k = (1 + (q : R) • (x i)⁻¹)⁻¹ * x k ∧
      y l = (1 + (q : R) • x i) * x l) ∧
    (j = m → k = l → y j = x i * x j ∧ y k = x i * x k)

end Canon.TriangleGluing
