import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SpanProduct

/-!
# Complete spans of planes exist

At a single point the plane there is a complete span, and products of complete spans at disjoint
colours are complete. So Morita planes have a complete span at every colour that is not empty.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneSpan.single`: the span at a single point.

## Main results

* `BraidedDualizability.BrTensModel.PlaneSpan.exists_isComplete`: complete spans exist.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {S : Fin m → Bool}

namespace PlaneSpan

/-- The span at a single point: the plane there. -/
def single (a : Fin m) (ha : S a = true) (hS : ∀ s, S s = true → ∀ t, S t = true → s = t)
    (hB : (B a).IsMorita) : PlaneSpan B S where
  plane := B a
  isMorita := hB
  pure i j h p q g :=
    (CollageSpan.single (B := fun a ↦ (B a).row p q g) a ha hS (hB.row p q g)).pure i j h
  isBase i j h p q g :=
    (CollageSpan.single (B := fun a ↦ (B a).row p q g) a ha hS (hB.row p q g)).isTransformationBase
      i j h
  isSpanning i j h p q g :=
    (CollageSpan.single (B := fun a ↦ (B a).row p q g) a ha hS (hB.row p q g)).isSpanningBase i j h
  rowStr p q g :=
    SpanStructure.ofSpan (CollageSpan.single (B := fun a ↦ (B a).row p q g) a ha hS (hB.row p q g))
  colStr i j h :=
    SpanStructure.ofSpan (CollageSpan.single (B := fun a ↦ (B a).col i j h) a ha hS (hB.col i j h))
  interchange_pure {p q r} g g' {i j l} h h' x y x' y' := by
    change (((B a).vprod g g').interchange h h' (x ⟨a, ha⟩) (y ⟨a, ha⟩) (x' ⟨a, ha⟩)
          (y' ⟨a, ha⟩)).hom ≫
        ((B a).vprod g g').map (h.trans h') (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
      ((B a).row p r (g.trans g')).mulHom h h' (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫
        (((B a).vprod g g').interchange h h' (x ⟨a, ha⟩) (y ⟨a, ha⟩) (x' ⟨a, ha⟩)
          (y' ⟨a, ha⟩)).hom
    simp
  unitIso_pure {p q r} g g' i := by
    change (((B a).vprod g g').unitIso i).hom ≫ ((B a).vprod g g').map le_rfl (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ (((B a).vprod g g').unitIso i).hom
    simp
  compIso_pure p {i j l} h h' := by
    change (((B a).vpoint p).compIso h h').hom ≫ 𝟙 _ =
      ((B a).row p p le_rfl).mulHom h h' (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫
        (((B a).vpoint p).compIso h h').hom
    simp
  pointUnit_pure p i := by
    change (((B a).vpoint p).unitIso i).hom ≫ 𝟙 _ = 𝟙 _ ≫ (((B a).vpoint p).unitIso i).hom
    simp

/-- The span at a single point is complete. -/
theorem isComplete_single (a : Fin m) (ha : S a = true)
    (hS : ∀ s, S s = true → ∀ t, S t = true → s = t) (hB : (B a).IsMorita) :
    (single a ha hS hB).IsComplete where
  row p q g :=
    have h' := CollageSpan.isComplete_single (B := fun a ↦ (B a).row p q g) a ha hS (hB.row p q g)
    ⟨h'.isMultilinear, h'.isMultilinearBase⟩
  col i j h :=
    have h' := CollageSpan.isComplete_single (B := fun a ↦ (B a).col i j h) a ha hS (hB.col i j h)
    ⟨h'.isMultilinear, h'.isMultilinearBase⟩

/-- Morita planes have a complete span at every colour that is not empty, which is the plane
itself at a single point. -/
theorem exists_isComplete (hB : ∀ a, (B a).IsMorita) (S : Fin m → Bool)
    (hne : ¬ IsColourEmpty S) :
    ∃ X : PlaneSpan B S, X.IsComplete ∧
      ∀ a, S a = true → (∀ s, S s = true → s = a) → X.plane = B a := by
  suffices ∀ (n : ℕ) (S : Fin m → Bool), (Finset.univ.filter fun s ↦ S s = true).card = n →
      ¬ IsColourEmpty S → ∃ X : PlaneSpan B S, X.IsComplete ∧
        ∀ a, S a = true → (∀ s, S s = true → s = a) → X.plane = B a from this _ S rfl hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hne
    obtain ⟨a, ha⟩ : ∃ a, S a = true := by
      by_contra h
      exact hne fun s ↦ Bool.eq_false_iff.2 fun hs ↦ h ⟨s, hs⟩
    by_cases hone : ∀ s, S s = true → s = a
    · have hS : ∀ s, S s = true → ∀ t, S t = true → s = t := fun s hs t ht ↦
        (hone s hs).trans (hone t ht).symm
      refine ⟨single a ha hS (hB a), isComplete_single a ha hS (hB a), fun b hb _ ↦ ?_⟩
      obtain rfl := hone b hb
      rfl
    · have hs : IsSingleColour fun (b : Fin m) x ↦ decide (x = b) := fun b x ↦ by simp
      obtain ⟨S', d, hS'⟩ := hs.exists_rest ha
      have hlt : ∀ {T : Fin m → Bool}, (∀ s, T s = true → S s = true) →
          (∃ s, S s = true ∧ T s = false) →
            (Finset.univ.filter fun s ↦ T s = true).card < n := fun {T} hle ⟨s, h₁, h₂⟩ ↦ hn ▸
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hle x hx).2 ⟨s, by simp [h₁], by simp [h₂]⟩)
      simp only [not_forall] at hone
      obtain ⟨b, hb, hba⟩ := hone
      obtain ⟨X, hX, -⟩ := ih _ (hlt (fun _ ↦ d.apply_left) ⟨b, hb, by simp [hba]⟩) _ rfl
        (hs.not_isColourEmpty a)
      have hb' : S' b = true := (d.apply_or hb).resolve_left (by simp [hba])
      obtain ⟨Y, hY, -⟩ := ih _ (hlt (fun _ ↦ d.apply_right) ⟨a, ha, hS'⟩) _ rfl
        fun e ↦ Bool.noConfusion ((e b).symm.trans hb')
      choose code box hd hbox using fun (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) ↦
        exists_codedProduct ((X.plane.row p q g).hom i j h) ((Y.plane.row p q g).hom i j h)
      exact ⟨prodSpan X Y d code box hd hbox, isComplete_prodSpan X Y d code box hd hbox hX hY,
        fun c _ hc ↦ absurd ((hc b hb).trans (hc a ha).symm) hba⟩

end PlaneSpan

end BraidedDualizability.BrTensModel

end
