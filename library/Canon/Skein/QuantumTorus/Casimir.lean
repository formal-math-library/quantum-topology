import Canon.Skein.QuantumTrace.ChekhovFock

noncomputable section

variable (R : Type*) [CommRing R]

namespace QuadraticPair

/-- An element `z` of the quantum torus `T_ω(E)` of a quadratic pair `(E, (·,·)_E)`, over any
commutative ring `R` at any unit `ω`, is a *Casimir element* if `z = Z_{e₀}` for some `e₀` in the
kernel of the pairing `(·,·)_E` over `ℤ` (`(e₀, e') = 0` for every `e' ∈ E`), not merely in the
left kernel `E_N` of its reduction mod `N`. Not claimed: that `z` is central. Centrality is no
clause of this predicate; it is the source's consequence of it (such `Z_{e₀}` commute with all
of `T_ω(E)` for every unit `ω`).
See more: korinman-stated-skein-survey, §3.1, prose, unnumbered.
Catalogue: qt-def-casimir-element-3. -/
def IsCasimir (ω : Rˣ) (P : QuadraticPair) (z : P.form.QuantumTorus R ω) : Prop :=
  ∃ e₀ ∈ LinearMap.ker P.form, z = LinearMap.BilinForm.QuantumTorus.monomial R ω P.form e₀

end QuadraticPair
