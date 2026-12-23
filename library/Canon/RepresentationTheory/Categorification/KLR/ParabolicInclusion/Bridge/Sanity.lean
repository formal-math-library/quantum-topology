import Canon.RepresentationTheory.Categorification.KLR.ParabolicInclusion.Bridge

noncomputable section

open QuiverHecke TensorProduct

namespace KLR.ParabolicInclusion.Bridge.Sanity

open SimpleGraph

section OneVertex

/-- The one-vertex graph.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
abbrev G₁ : SimpleGraph (Fin 1) := ⊥

/-- At one vertex every sequence of the right length lies
in `Seq(ν)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
prose preceding (2.9).
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
theorem mem_seq_one (ν : Fin 1 →₀ ℕ) (i : Fin ν.degree → Fin 1) : i ∈ KLR.seq ν.degree ν := by
  change Finset.univ.val.map i = Finsupp.toMultiset ν
  obtain rfl : i = fun _ => 0 := Subsingleton.elim _ _
  rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin, eq_comm,
    Multiset.eq_replicate]
  exact ⟨(Finsupp.card_toMultiset ν).trans rfl, fun b _ => Subsingleton.elim _ _⟩

/-- The one-vertex weights: `i + 2i = 3i`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
theorem single_one_add_two : Finsupp.single (0 : Fin 1) 1 + Finsupp.single 0 2 =
    Finsupp.single 0 3 := by
  rw [← Finsupp.single_add]

/-- The strand of `NH₁`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
abbrev a₁ : Fin (Finsupp.single (0 : Fin 1) 1).degree :=
  ⟨0, by rw [Finsupp.degree_single]; omega⟩

/-- The crossing of `NH₂`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered, pdf p. 31.
Catalogue: qt-con-klr-parabolic-inclusion-by-juxtaposition. -/
abbrev c₂ : Fin ((Finsupp.single (0 : Fin 1) 2).degree - 1) :=
  ⟨0, by rw [Finsupp.degree_single]; omega⟩

end OneVertex

end KLR.ParabolicInclusion.Bridge.Sanity
