/-
Tests for the disjoint union on the spaces of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Product
import Canon.Published2.ChordUnion.Space

/-!
# Tests for the disjoint union on the spaces of chord diagrams

* On classes of diagrams the union is the class of the disjoint union; so numbers of chords add.
* A connected sum with a circle of one diagram can be taken before or after the union.
* The projection to unframed chord diagrams respects the union.
* A union that is not zero without framing, and one that is.
-/

namespace Published2.ChordUnion.SpaceSanity

open ChordDiagram

variable {a b : ℕ} {R : Type*} [CommRing R]

/-- Property. On classes of diagrams the union is the class of the disjoint union. -/
theorem union_of (D : OnCircles a) (E : OnCircles b) :
    union R a b (Space.of R D) (Space.of R E) = Space.of R (diagram D E) := by
  refine (LinearMap.liftQ₂_mk _ _ _ _).trans ?_
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, LinearMap.id_apply]

/-- Value. One chord next to two crossing chords, over the integers. -/
theorem union_chord_cross :
    union ℤ 1 1 (Space.of ℤ (OnCircles.mk ![[0, 0]] (by decide)))
        (Space.of ℤ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
      Space.of ℤ (OnCircles.mk ![[0, 0], [1, 2, 1, 2]] (by decide)) := by
  rw [union_of, diagram_mk]
  exact congrArg (Space.of ℤ) (by decide)

/-- Property. Numbers of chords add: the union of an element of degree `m` and an element of degree
`n` has degree `m + n`. -/
theorem union_mem_degree {m n : ℕ} {x : Space R a} {y : Space R b} (hx : x ∈ Space.degree R a m)
    (hy : y ∈ Space.degree R b n) : union R a b x y ∈ Space.degree R (a + b) (m + n) := by
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨E, rfl, rfl⟩ := h
    obtain ⟨v, hv, rfl⟩ := E.exists_mk
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨D, rfl, rfl⟩ := h
      obtain ⟨u, hu, rfl⟩ := D.exists_mk
      rw [union_of, diagram_mk, ← order_mk_words]
      exact Space.of_mem_degree R _
    | zero => exact (union R a b).map_zero₂ _ ▸ zero_mem _
    | add _ _ _ _ h₁ h₂ => exact (union R a b).map_add₂ _ _ _ ▸ add_mem h₁ h₂
    | smul r _ _ h => exact (union R a b).map_smul₂ r _ _ ▸ Submodule.smul_mem _ r h
  | zero => exact (map_zero (union R a b x)).symm ▸ zero_mem _
  | add _ _ _ _ h₁ h₂ => exact (map_add (union R a b x) _ _).symm ▸ add_mem h₁ h₂
  | smul r _ _ h => exact (map_smul (union R a b x) r _).symm ▸ Submodule.smul_mem _ r h

/-- Property. On classes of unframed diagrams the union is the class of the disjoint union. -/
theorem reducedUnion_of (D : OnCircles a) (E : OnCircles b) :
    reducedUnion R a b (ReducedSpace.of R D) (ReducedSpace.of R E) =
      ReducedSpace.of R (diagram D E) := by
  refine (LinearMap.liftQ₂_mk _ _ _ _).trans ?_
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, Space.toReduced_of]

/-- Value. Two crossing chords next to a circle without chords, over the integers. -/
theorem reducedUnion_cross_empty :
    reducedUnion ℤ 1 1 (ReducedSpace.of ℤ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
        (ReducedSpace.of ℤ (OnCircles.mk ![[]] (by decide))) =
      ReducedSpace.of ℤ (OnCircles.mk ![[0, 1, 0, 1], []] (by decide)) := by
  rw [reducedUnion_of, diagram_mk]
  exact congrArg (ReducedSpace.of ℤ) (by decide)

/-- Property. The projection to unframed chord diagrams respects the disjoint union. -/
theorem toReduced_union (x : Space R a) (y : Space R b) :
    Space.toReduced R (a + b) (union R a b x y) =
      reducedUnion R a b (Space.toReduced R a x) (Space.toReduced R b y) := by
  have h : (union R a b).compr₂ (Space.toReduced R (a + b)) =
      (reducedUnion R a b).compl₁₂ (Space.toReduced R a) (Space.toReduced R b) :=
    Space.hom_ext fun D => Space.hom_ext fun E => by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, union_of, Space.toReduced_of,
        Space.toReduced_of, Space.toReduced_of, reducedUnion_of]
  exact LinearMap.congr_fun₂ h x y

/-- Property. A connected sum with a circle of the first diagram can be taken before or after the
disjoint union. -/
theorem union_connectedSum_left (i : Fin a) (z : Space R 1) (x : Space R a) (y : Space R b) :
    union R a b (Space.connectedSum i z x) y =
      Space.connectedSum (Fin.castAdd b i) z (union R a b x y) := by
  have hw : ∀ (t : Fin 1 → List ℕ) (u : Fin a → List ℕ) (v : Fin b → List ℕ),
      words (sumWords i t u) v = fun c => (sumWords (Fin.castAdd b i) t (words u v) c).map
        fun x => if x % 2 = 1 then 2 * x else if x % 4 = 0 then x else x / 2 := by
    intro t u v
    funext c
    unfold sumWords spliceWords
    induction c using Fin.addCases with
    | left c =>
      rw [words_castAdd]
      by_cases hc : c = i
      · subst hc
        rw [prependAt_self, prependAt_self, words_castAdd]
        simp only [List.map_append, List.map_map]
        congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;> simp only [Function.comp_apply] <;>
          split_ifs <;> omega
      · rw [prependAt_of_ne _ hc, prependAt_of_ne _ fun h => hc (Fin.castAdd_injective a b h),
          words_castAdd]
        simp only [List.map_map]
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp_apply]
        split_ifs <;> omega
    | right c =>
      have hc : Fin.natAdd a c ≠ Fin.castAdd b i := fun h => by
        have h1 := congrArg Fin.val h
        have h2 := i.2
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
        omega
      rw [words_natAdd, prependAt_of_ne _ hc, words_natAdd]
      simp only [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      split_ifs <;> omega
  have key : ∀ (B : OnCircles 1) (D : OnCircles a) (E : OnCircles b),
      union R a b (Space.connectedSum i (Space.of R B) (Space.of R D)) (Space.of R E) =
        Space.connectedSum (Fin.castAdd b i) (Space.of R B)
          (union R a b (Space.of R D) (Space.of R E)) := by
    intro B D E
    obtain ⟨t, ht, rfl⟩ := B.exists_mk
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    obtain ⟨v, hv, rfl⟩ := E.exists_mk
    have htu : IsCode (sumWords i t u) := IsCode.spliceWords injective_two_mul_add_one
      injective_two_mul two_mul_add_one_ne_two_mul i ht hu
    rw [Space.connectedSum_of_mk, Space.ofWords_of_isCode R htu, union_of, union_of, diagram_mk,
      diagram_mk, Space.connectedSum_of_mk, ← Space.ofWords_of_isCode, hw]
    refine Space.ofWords_map R _ _ fun x _ y _ hxy => ?_
    split_ifs at hxy <;> omega
  have h₁ : ∀ (B : OnCircles 1) (D : OnCircles a), union R a b (Space.connectedSum i (Space.of R B)
      (Space.of R D)) = (Space.connectedSum (Fin.castAdd b i) (Space.of R B)).comp
        (union R a b (Space.of R D)) := fun B D => Space.hom_ext (key B D)
  have h₂ : ∀ B : OnCircles 1, ((union R a b).flip y).comp (Space.connectedSum i (Space.of R B)) =
      (Space.connectedSum (Fin.castAdd b i) (Space.of R B)).comp ((union R a b).flip y) :=
    fun B => Space.hom_ext fun D => LinearMap.congr_fun (h₁ B D) y
  have h₃ : ((union R a b).flip y).comp ((Space.connectedSum i).flip x) =
      (Space.connectedSum (Fin.castAdd b i)).flip (union R a b x y) :=
    Space.hom_ext fun B => LinearMap.congr_fun (h₂ B) x
  exact LinearMap.congr_fun h₃ z

/-- Value. Two crossing chords next to a circle without chords are not zero, even unframed. -/
theorem reducedUnion_ne_zero [Nontrivial R] :
    reducedUnion R 1 1 (ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
      (ReducedSpace.of R (OnCircles.mk ![[]] (by decide))) ≠ 0 := by
  rw [reducedUnion_of, diagram_mk]
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R (0 : Fin 2)
  intro h
  have h1 := hε _ (isCode_words (u := ![[0, 1, 0, 1]]) (v := ![[]]) (by decide) (by decide))
  rw [h, map_zero, if_pos (by decide)] at h1
  exact zero_ne_one h1

/-- Value. A diagram next to a circle with one chord is zero as an unframed diagram. -/
theorem reducedUnion_chord (x : ReducedSpace R a) :
    reducedUnion R a 1 x (ReducedSpace.of R (OnCircles.mk ![[0, 0]] (by decide))) = 0 := by
  rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord R (by decide), map_zero]

end Published2.ChordUnion.SpaceSanity
