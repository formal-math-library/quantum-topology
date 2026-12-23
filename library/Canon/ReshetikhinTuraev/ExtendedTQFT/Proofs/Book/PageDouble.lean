/-
The double of the page of an open book is a closed surface.
-/
import Canon.Lemmas.Bordism.ComponentCount
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Signature.Model.ReversedBallHom
import Canon.Lemmas.Surface.BordismModel
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells

/-!
# The double of the page of an open book

The page of an open book with `n + 1` holes, glued to its reverse along the holes, is a connected
closed surface of genus `n`.

## Main definitions

* `PlanarBook.IsForest W`: every component of the surface `W` has genus zero and one incoming
  circle.

## Main results

* `PlanarBook.isForest_coproduct`, `PlanarBook.isForest_product`: the coproducts and the reversed
  products of a circle are forests.
* `PlanarBook.isOfType_pageDouble`: the type of the double of the page.
-/

open Function BordismB CategoryTheory CategoryTheory.Bicategory Oriented Oriented.CobBicat
open BordismPresentation.Model BordismPresentation.Signature
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PlanarBook

variable {M N P M' N' : ClosedOrientedManifold 1}

/-- Every component of a surface has genus zero and one incoming circle. -/
structure IsForest (W : BordismB M N) : Prop where
  /-- Every component has an incoming circle. -/
  surjective : Surjective W.compIn
  /-- There are as many components as incoming circles. -/
  card_eq : Fintype.card (ConnectedComponents W.carrier) =
    Fintype.card (ConnectedComponents M.carrier)
  /-- The components have genus zero. -/
  sum_genus : ∑ c, genus W c = 0

/-- A gluing of two forests is a forest. -/
theorem IsForest.glue {W : BordismB M N} {W' : BordismB N P} {X : BordismB M P} {i j}
    (h : IsForest W) (h' : IsForest W') (hX : IsGluing W W' X i j) : IsForest X := by
  have hs := hX.surjective_compIn h.surjective h'.surjective
  have hc := Fintype.card_le_of_surjective _ hs
  have hg := hX.sum_genus_add
  rw [h.card_eq, h'.card_eq, h.sum_genus, h'.sum_genus] at hg
  exact ⟨hs, by omega, by omega⟩

/-- A disjoint union of two forests is a forest. -/
theorem IsForest.sum {W : BordismB M N} {W' : BordismB M' N'} (h : IsForest W)
    (h' : IsForest W') : IsForest (W.sum W') where
  surjective := surjective_compIn_sum h.surjective h'.surjective
  card_eq := by
    rw [card_connectedComponents_sum, h.card_eq, h'.card_eq]
    exact (card_circles_tensorObj M M').symm
  sum_genus := by rw [sum_genus_sum, h.sum_genus, h'.sum_genus]

/-- A disjoint union of two reversed forests is a reversed forest. -/
theorem IsForest.reverse_sum {W : BordismB M N} {W' : BordismB M' N'} (h : IsForest W.reverse)
    (h' : IsForest W'.reverse) : IsForest (W.sum W').reverse := by
  rw [BordismB.reverse_sum]
  exact h.sum h'

/-- A connected surface of genus zero with one incoming circle is a forest. -/
theorem isForest_of_connectedSpace {W : BordismB circle N}
    (h : ConnectedSpace W.carrier ∧ ∀ c, genus W c = 0) : IsForest W :=
  have := h.1
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  ⟨surjective_compIn_of_connectedSpace W,
    (card_connectedComponents_eq_one W).trans card_circles_circle.symm,
    Finset.sum_eq_zero fun c _ => h.2 c⟩

/-- A connected surface of genus zero with one outgoing circle is a reversed forest. -/
theorem isForest_reverse {W : BordismB M circle}
    (h : ConnectedSpace W.carrier ∧ ∀ c, genus W c = 0) : IsForest W.reverse :=
  isForest_of_connectedSpace ⟨h.1, fun c => (genus_reverse W c).trans (h.2 c)⟩

theorem connectedSpace_and_genus_cylinder :
    ConnectedSpace (cylinder circle).carrier ∧ ∀ c, genus (cylinder circle) c = 0 :=
  ⟨inferInstanceAs (ConnectedSpace (Set.Icc (0 : ℝ) 1 × Circle)), fun c => genus_ofDiffeo
    (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (Manifold.Orientation.Preserves.id _) c⟩

/-- A forest with one tree, closed up at the root, is connected of genus zero. -/
theorem IsForest.cap {U : BordismB M circle} {F : BordismB circle N} {X : BordismB M N} {i j}
    (hF : IsForest F) (hU : ConnectedSpace U.carrier ∧ ∀ c, genus U c = 0)
    (hX : IsGluing U F X i j) :
    Fintype.card (ConnectedComponents X.carrier) = 1 ∧ ∑ c, genus X c = 0 := by
  have := hU.1
  have hc := hX.card_connectedComponents_eq_one (card_connectedComponents_eq_one U) hF.surjective
  have hg := hX.sum_genus_add
  rw [hc, hF.card_eq, hF.sum_genus, card_connectedComponents_eq_one U,
    Finset.sum_eq_zero fun c _ => hU.2 c] at hg
  exact ⟨hc, by omega⟩

/-- Two connected surfaces of genus zero glued along `n + 1` circles make a closed surface of
genus `n`. -/
theorem isOfType_glue {A : BordismB (.empty 1) P} {B : BordismB P (.empty 1)} {n : ℕ}
    (hP : Fintype.card (ConnectedComponents P.carrier) = n + 1)
    (hA : Fintype.card (ConnectedComponents A.carrier) = 1 ∧ ∑ c, genus A c = 0)
    (hB : Fintype.card (ConnectedComponents B.reverse.carrier) = 1 ∧ ∑ c, genus B.reverse c = 0) :
    Surface.IsOfType (glue A B).carrier n 0 0 := by
  have hB₁ : Fintype.card (ConnectedComponents B.carrier) = 1 := hB.1
  have hB₂ : ∑ c, genus B c = 0 :=
    (Finset.sum_congr rfl fun c _ => (genus_reverse B c).symm).trans hB.2
  have hG := isGluing_glueL_glueR A B
  have hs : Surjective B.compIn := fun c => by
    obtain ⟨v⟩ : Nonempty (ConnectedComponents P.carrier) := Fintype.card_pos_iff.1 (by omega)
    exact ⟨v, Fintype.card_le_one_iff.1 hB₁.le _ _⟩
  have hc := hG.card_connectedComponents_eq_one hA.1 hs
  have hg := hG.sum_genus_add
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 hc
  have : ConnectedSpace (glue A B).carrier := by
    rw [connectedSpace_iff_connectedComponent]
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    exact ⟨x, Set.eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.1 (hv _)⟩
  rw [hc, hA.1, hB₁, hA.2, hB₂, hP, Finset.sum_eq_single v (fun b _ hb => absurd (hv b) hb)
    fun h => absurd (Finset.mem_univ v) h] at hg
  have h := isOfType_carrier_of_connectedSpace (glue A B) v
  have e : Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
    card_circles_unit
  rwa [show genus (glue A B) v = n by omega, e, add_zero] at h

/-- A power of the circle is that many circles. -/
theorem card_circles_power (I : BuildInput) :
    ∀ n, Fintype.card (ConnectedComponents (power I.data n).as.carrier) = n
  | 0 => card_circles_unit
  | n + 1 => by
    have e := card_circles_tensorObj circle (power I.data n).as
    rw [card_circles_circle, card_circles_power I n] at e
    exact e.trans (Nat.add_comm 1 n)

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

theorem isForest_comul : IsForest I.data.comul := by
  obtain ⟨ι, κ, hm, -⟩ := hI.circleCells
  exact isForest_reverse (connectedSpace_and_genus_eq_zero_of_isPantsModel hm)

theorem isForest_counit : IsForest I.data.counit := by
  obtain ⟨ι, κ, -, hu, -⟩ := hI.circleCells
  exact isForest_reverse (connectedSpace_and_genus_eq_zero_of_isDiscModel hu)

/-- **The coproduct of a circle is a forest.** -/
theorem isForest_coproduct : ∀ n, IsForest (coproduct I.data n)
  | 0 => isForest_counit hI
  | n + 1 => (isForest_comul hI).glue
    ((isForest_of_connectedSpace connectedSpace_and_genus_cylinder).sum (isForest_coproduct n))
    (isGluing_glueL_glueR _ _)

/-- **The product is a reversed forest.** -/
theorem isForest_product : ∀ n, IsForest (BordismB.reverse (product I.data n))
  | 0 => isForest_counit hI
  | n + 1 => (isForest_comul hI).glue
    ((isForest_reverse connectedSpace_and_genus_cylinder).reverse_sum (isForest_product n))
    (isGluing_glueL_glueR _ _).reverse

/-- **The double of the page** with `n + 1` holes is a connected closed surface of genus `n`. -/
theorem isOfType_pageDouble (n : ℕ) :
    Surface.IsOfType (BordismB.carrier (glue (glue I.data.unit (coproduct I.data (n + 1)))
      (glue (product I.data (n + 1)) I.data.counit))) n 0 0 := by
  obtain ⟨ι, κ, -, hu, -⟩ := hI.circleCells
  let U : BordismB (.empty 1) circle := I.unit
  have hU : ConnectedSpace U.carrier ∧ ∀ c, genus U c = 0 :=
    connectedSpace_and_genus_eq_zero_of_isDiscModel hu
  have hU' : ConnectedSpace U.reverse.reverse.carrier ∧ ∀ c, genus U.reverse.reverse c = 0 :=
    ⟨hU.1, fun c => (genus_reverse U.reverse c).trans ((genus_reverse U c).trans (hU.2 c))⟩
  exact isOfType_glue (card_circles_power I (n + 1))
    ((isForest_coproduct hI (n + 1)).cap hU (isGluing_glueL_glueR _ _))
    ((isForest_product hI (n + 1)).cap hU' (isGluing_glueL_glueR _ _).reverse)

end FurtherProofs.PlanarBook
