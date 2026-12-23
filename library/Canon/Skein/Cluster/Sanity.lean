import Canon.Skein.Cluster
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open Set ArcMarkedSurface Kauffman LinearMap.BilinForm ClusterAlgebra Matrix
open scoped Manifold

namespace ClusterSanity

section FrobeniusWitness

/-- A primitive cube root of unity `e^{2πi/3} ∈ ℂˣ`. -/
def zeta3 : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

/-- `e^{2πi/3}` has order `3`. -/
theorem orderOf_zeta3 : orderOf zeta3 = 3 := by
  rw [← orderOf_units, zeta3, IsUnit.unit_spec,
    ← (Complex.isPrimitiveRoot_exp 3 (by norm_num)).eq_orderOf]

end FrobeniusWitness

open unitInterval

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {R : Type*} [CommRing R]
  {A : Rˣ}

section Reduced

/-- With `n = 0` the empty list enumerates `P^∂` exactly when there is no edge.
Catalogue: qt-def-reduced-element-of-the-localized-m-ller-algebra. -/
theorem isCornerArcEnumeration_zero_iff :
    S.IsCornerArcEnumeration o (Fin.elim0 : Fin 0 → S.Tangle) ↔ IsEmpty S.Edge :=
  ⟨fun ⟨e, _, _⟩ => e.symm.isEmpty,
    fun _ => ⟨Equiv.equivOfIsEmpty _ _, Fin.elim0, fun i => i.elim0⟩⟩

/-- An enumeration lists one corner arc per edge: a list of the wrong length is excluded.
Catalogue: qt-def-reduced-element-of-the-localized-m-ller-algebra. -/
theorem card_edge_eq_of_isCornerArcEnumeration {n : ℕ} {α : Fin n → S.Tangle}
    (hα : S.IsCornerArcEnumeration o α) : Nat.card S.Edge = n := by
  obtain ⟨e, -, -⟩ := hα
  rw [← Nat.card_congr e, Nat.card_fin]

/-- The exponent-free element `[D]` is reduced.
Catalogue: qt-def-reduced-element-of-the-localized-m-ller-algebra. -/
theorem isReducedFor_zero {n : ℕ} {α : Fin n → S.Tangle} (hα : S.IsCornerArcEnumeration o α)
    (D : S.Tangle) : D.IsReducedFor o α 0 :=
  ⟨hα, fun _ => Or.inl rfl⟩

/-- `α(p_i) · α(p_i)^{-1}` is not reduced: the corner arc cancels against its own inverse.
Catalogue: qt-def-reduced-element-of-the-localized-m-ller-algebra. -/
theorem not_isReducedFor_cornerArc {n : ℕ} {α : Fin n → S.Tangle}
    (hα : S.IsCornerArcEnumeration o α) (i : Fin n) : ¬(α i).IsReducedFor o α (Pi.single i 1) := by
  rintro ⟨-, h⟩
  obtain ⟨e, b, hb⟩ := hα
  rcases h i with h0 | h1
  · simp at h0
  · obtain ⟨⟨-, hcard, -⟩, hk⟩ := hb i
    have hne : Nonempty (α i).κ := (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨j⟩ := hne
    exact (h1 (b i) (e i) (hb i) j).1 (hk j).1

/-- With no boundary edge there is no corner arc, so nothing is inverted.
Catalogue: qt-def-localized-m-ller-algebra. -/
theorem closure_cornerArcs_eq_bot_of_isEmpty [IsEmpty S.Edge] :
    Submonoid.closure (MullerSkeinAlgebra.cornerArcs S o R A) = ⊥ := by
  rw [show MullerSkeinAlgebra.cornerArcs S o R A = ∅ from
    eq_empty_of_forall_notMem fun _ h => isEmptyElim h.choose, Submonoid.closure_empty]

end Reduced

end ClusterSanity
