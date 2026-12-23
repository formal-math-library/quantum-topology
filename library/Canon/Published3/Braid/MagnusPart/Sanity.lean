import Canon.Lemmas.Braid.DiagramClass
import Canon.Lemmas.Braid.Magnus.LowerCentral
import Canon.Published3.Braid.MagnusPart

/-!
# Tests for the degree-`n` part of the Magnus expansion

The singular pure braids with `n` double points go to their chord diagrams; in particular a product
of differences `A i j - 1` goes to the diagram with the corresponding chords.  The map is onto, its
kernel is the next power of the augmentation ideal, it is inverse to the canonical map on the
quotient, and it is multiplicative.
-/

namespace Published3.magnusPart.Sanity

open Braid ChordDiagram MonoidAlgebra GroupAlgebra SingularBraidMonoid

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The value is the term with `n` chords of the linear extension of the Magnus expansion. -/
theorem coe_eq (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
    (magnusPart R m n x : HorizontalAlgebra R m) =
      GradedCompletion.component _ n
        (Finsupp.linearCombination R (magnus R m) (x : MonoidAlgebra R _).coeff) := by
  simp only [magnusPart, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.subtype_apply, LinearEquiv.coe_coe, coeffLinearEquiv_apply, map_sum, map_smul,
    AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]

/-! ### Values -/

/-- If the canonical map takes a combination `D` of diagrams to the class of `x`, then `D` is the
value at `x`. -/
theorem eq_of_diagramClass_eq {D : ↥(HorizontalAlgebra.gradedPart R m n)}
    {x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)}
    (h : diagramClass R m n D = Submodule.Quotient.mk x) : magnusPart R m n x = D :=
  Subtype.ext <| (coe_eq x).trans (leading_eq_of_diagramClass_eq h)

/-- Value: in degree `0` the trivial braid goes to the empty diagram. -/
theorem one_eq :
    magnusPart R m 0 ⟨1, one_mem_pow_zero⟩ = ⟨1, SetLike.GradedOne.one_mem⟩ :=
  eq_of_diagramClass_eq (diagramClass_ofWord [] rfl)

/-- Value: the difference `A i j - 1` goes to the chord joining the strands `i` and `j`. -/
theorem single_sub_one_eq (i j : Fin m) (h : i ≠ j) :
    magnusPart R m 1 ⟨single (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ :
        ↥(PureBraidGroup m)) (1 : R) - 1, single_sub_one_mem_pow_one _⟩ =
      ⟨HorizontalAlgebra.chord R i j h, HorizontalAlgebra.chord_mem_gradedPart_one i j h⟩ :=
  eq_of_diagramClass_eq ((diagramClass_eq_mk_iff _ _).2 (canonical_chord i j h))

/-- Value: the product `(A i j - 1) * (A k l - 1)` goes to the diagram with the chord joining `i`
and `j` on top of the chord joining `k` and `l`. -/
theorem single_sub_one_mul_eq (i j k l : Fin m) (hij : i ≠ j) (hkl : k ≠ l) :
    magnusPart R m 2
        ⟨(single (⟨PureBraidGroup.A i j, PureBraidGroup.A_mem i j⟩ : ↥(PureBraidGroup m))
            (1 : R) - 1) *
          (single (⟨PureBraidGroup.A k l, PureBraidGroup.A_mem k l⟩ : ↥(PureBraidGroup m))
            (1 : R) - 1), single_sub_one_mul_mem_pow_two _ _⟩ =
      ⟨HorizontalAlgebra.chord R i j hij * HorizontalAlgebra.chord R k l hkl,
        chord_mul_chord_mem i j k l hij hkl⟩ :=
  eq_of_diagramClass_eq (diagramClass_chord_mul_chord i j k l hij hkl)

/-- A singular pure braid with `n` double points goes to its chord diagram. -/
theorem chordDiagram_eq (s : SingularBraidMonoid m) (hs : SingularBraidMonoid.toPerm m s = 1)
    (hd : s.doublePoints = n)
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R))
    (hx : MonoidAlgebra.mapDomain Subtype.val x.val = desingularize R m s) :
    (magnusPart R m n x : HorizontalAlgebra R m) = chordDiagram R m s := by
  subst hd
  exact (coe_eq x).trans (leading_eq_chordDiagram hs hx)

/-! ### Properties -/

/-- On the quotient of `J ^ n` by `J ^ (n + 1)` the map is inverse to the canonical map, which takes
a diagram to the class of a singular braid with this diagram. -/
theorem diagramClass_eq (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
    diagramClass R m n (magnusPart R m n x) = Submodule.Quotient.mk x := by
  obtain ⟨D, hD⟩ := diagramClass_surjective (R := R) (Submodule.Quotient.mk x)
  rw [eq_of_diagramClass_eq hD, hD]

/-- The kernel is the next power of the augmentation ideal. -/
theorem eq_zero_iff (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ n).restrictScalars R)) :
    magnusPart R m n x = 0 ↔ (x : MonoidAlgebra R ↥(PureBraidGroup m)) ∈
      augmentationIdealB R ↥(PureBraidGroup m) ^ (n + 1) := by
  rw [← diagramClass_injective.eq_iff, diagramClass_eq, map_zero, Submodule.Quotient.mk_eq_zero]
  rfl

/-- Every combination of diagrams with `n` chords is a value. -/
theorem surjective : Function.Surjective (magnusPart R m n) := by
  intro D
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (diagramClass R m n D)
  exact ⟨x, eq_of_diagramClass_eq hx.symm⟩

/-- The product of two elements goes to the product of their values. -/
theorem mul_eq {a b : ℕ}
    (x : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ a).restrictScalars R))
    (y : ↥((augmentationIdealB R ↥(PureBraidGroup m) ^ b).restrictScalars R)) :
    (magnusPart R m (a + b) ⟨(x : MonoidAlgebra R ↥(PureBraidGroup m)) * y, mul_mem_pow_add x y⟩ :
        HorizontalAlgebra R m) =
      magnusPart R m a x * magnusPart R m b y := by
  rw [coe_eq, coe_eq, coe_eq]
  exact leading_mul R (mem_augPow_of_mem_pow x) (mem_augPow_of_mem_pow y)

end Published3.magnusPart.Sanity
