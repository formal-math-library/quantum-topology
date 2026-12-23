import Canon.WKnot.FiniteType.Statements
import Canon.Lemmas.WKnot.FiniteType

/-!
# Expansion of long w-knots: proof

The expansion of Bar-Natan and Dancso, Theorem 3.10, is the linear map `WKnot.expansionMap`:
on the Gauss diagram of a long w-knot every arrow of sign `s` is replaced by the exponential
of `s` times the arrow, a power of an arrow being a bundle of parallel arrows. Its terms are
invariant under the moves of long w-knot diagrams (`WKnot.expansionTerm_eq_of_wMove`), it is
universal (`WKnot.isExpansion_expansionMap`), and its term of degree `m` induces the
isomorphism `WKnot.grSymbolMap m` from the quotient of the steps `m` and `m + 1` of the
Vassiliev filtration to the arrow diagrams of degree `m`.
-/

namespace WKnot

/-- **Expansion of long w-knots** (Bar-Natan–Dancso, Theorem 3.10): the quotients of
consecutive steps of the Vassiliev filtration of long w-knots are the parts of fixed degree of
the space of arrow diagrams modulo 6T, TC and RI, there is an expansion whose lowest term on
each step is this identification, and every weight system integrates.

Route: the expansion is `WKnot.expansionMap`; on the long w-knot of a Gauss diagram its term of
degree `n` is `WKnot.expansionTerm` (`WKnot.expansionMap_single_mk`), the sum over all ways of
replacing each arrow by a bundle of `k` parallel arrows, with the coefficient `sign ^ k / k!` for
each arrow, as in Remark 3.11 of the source. The source refers to its Theorem 2.15 for the
invariance and for the universality. Invariance is `WKnot.expansionTerm_eq_of_wMove`. For the third
Reidemeister move (`WKnot.expansionTerm_triangleSwap`, from `WKnot.expSum_cable_triangleSwap`) the
identity of exponentials of Theorem 2.15 and Remark 2.16 is `WKnot.exp_triple_comm`; as in the
source it rests on the commutation of the two arrows that leave the top strand (TC,
`WKnot.ArrowSpace.ofWord_swap_tails`) and of their sum with the third arrow (the 4T relation of the
source, which is 6T, `WKnot.ArrowSpace.ofWord_sixTerm`, less the two terms that TC cancels), and it
is carried to arrow diagrams by `WKnot.exists_triangleMap`. For the relation OC
(`WKnot.expansionTerm_swapLetters_inl`) TC alone is used
(`WKnot.ArrowSpace.ofWord_cable_swap_tails`). Universality is `WKnot.isExpansion_expansionMap`, from
`WKnot.sum_powerset_expansionTerm_of_lt` and `WKnot.sum_powerset_expansionTerm_card`. That every
weight system integrates (`WKnot.exists_invariant_of_weightSystem`) follows as the source says: a
functional on the arrow diagrams of degree `m` is composed with the term of degree `m` of the
expansion. Departures: the source checks R3 for positive crossings and OC, both for braids; here R3
is proved for every order of the three strands along the skeleton and all signs that the move allows
(`WKnot.exp_triple_comm_neg` for opposite signs), the second Reidemeister move is
`WKnot.expansionTerm_deleteArrow_pair` (two bundles of parallel arrows of opposite signs cancel,
`WKnot.ArrowSpace.ofWord_cable_parallel`), and the spun first Reidemeister move is
`WKnot.expansionTerm_swapLetters_kink` (a bundle of isolated arrows may be turned over,
`WKnot.ArrowSpace.ofWord_kink_block`, from 6T, TC and RI). Universality is proved directly in every
degree, by inclusion and exclusion over the semi-virtual crossings, not from the case of degree one
and multiplicativity. Part (1), for which the source gives no argument, is `WKnot.grSymbolMap`, the
term of lowest degree of the expansion on each step of the filtration: it is onto by
`WKnot.exists_singularDiagram_symbol` and one to one by `WKnot.exists_symbol_section`, where the
resolution of the diagram with all crossings positive and semi-virtual above an arrow diagram
respects 6T, TC and RI modulo the next step of the filtration (`WKnot.resW_sixTerm_mem`,
`WKnot.ArrowDiagram.resolution_eq_of_tcPair`, `WKnot.ArrowDiagram.resolution_eq_of_riPair`), and the
resolution of a singular diagram depends, modulo the next step, only on its underlying arrow diagram
(`WKnot.SingularDiagram.resolution_sub_mem`, from `WKnot.resW_sub_resW_positive_mem`). -/
theorem exists_expansion_longWKnot_proved :
    ∃ φ : (m : ℕ) →
        (↥(vassilievFiltration m) ⧸
            (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)) ≃ₗ[ℚ]
          ↥(ArrowSpace.degreePart m),
      (∀ (m : ℕ) (x : vassilievFiltration m) (K : SingularDiagram),
          K.semivirtual.card = m → (x : LongWKnot →₀ ℚ) = K.resolution →
            (φ m (Submodule.Quotient.mk x) : ArrowSpace) = K.symbol) ∧
        (∃ Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion,
          IsExpansion Z ∧
            ∀ (m : ℕ) (x : vassilievFiltration m),
              (∀ k < m, Z x k = 0) ∧ Z x m = φ m (Submodule.Quotient.mk x)) ∧
        ∀ (m : ℕ) (W : ↥(ArrowSpace.degreePart m) →ₗ[ℚ] ℚ),
          ∃ V : (LongWKnot →₀ ℚ) →ₗ[ℚ] ℚ,
            (∀ x ∈ vassilievFiltration (m + 1), V x = 0) ∧
              ∀ (K : SingularDiagram) (y : ArrowSpace.degreePart m),
                K.semivirtual.card = m → (y : ArrowSpace) = K.symbol → V K.resolution = W y := by
  refine ⟨fun m => LinearEquiv.ofBijective (grSymbolMap m)
    ⟨grSymbolMap_injective m, grSymbolMap_surjective m⟩, ?_, ⟨expansionMap,
    isExpansion_expansionMap, ?_⟩, exists_invariant_of_weightSystem⟩
  · intro m x K hK hx
    show ((grSymbolMap m (Submodule.Quotient.mk x) : ArrowSpace.degreePart m) : ArrowSpace) =
      K.symbol
    rw [grSymbolMap_mk, hx, ← hK]
    exact (isExpansion_expansionMap K).2
  · intro m x
    exact ⟨fun k hk => expansionMap_apply_eq_zero_of_mem x.2 hk, rfl⟩

end WKnot
