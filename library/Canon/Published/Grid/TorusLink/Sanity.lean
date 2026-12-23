/-
Tests for the standard grid diagram of a negative torus link.
-/
import Canon.Published.Grid.TorusLink
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Tests for `Published.Grid.negativeTorusLink`

* Examples: `negativeTorusLink 1 1` presents the unknot, `negativeTorusLink 2 2` the Hopf link and
  `negativeTorusLink 3 2` the left-handed trefoil.
* Values: the rows of the `X`s; two columns lie on the same component exactly when they are
  congruent modulo `gcd(p, q)`, and the link has `gcd(p, q)` components.
* Non-example: `negativeTorusLink 2 2` does not present the mirror image of the Hopf link.
-/

namespace Published.Grid

namespace TorusLinkSanity

open _root_.Grid

variable (p q : ℕ) [NeZero p] [NeZero q]

/-- Value: the rows of the `O`s and of the `X`s of the diagram of the left-handed trefoil. -/
theorem rows_negativeTorusLink_three_two :
    ⇑(negativeTorusLink 3 2).O = ![0, 1, 2, 3, 4] ∧
      ⇑(negativeTorusLink 3 2).X = ![2, 3, 4, 0, 1] := by
  decide

/-- Value: the `X` of each of the first `p` columns lies `q` rows above the `O`. -/
theorem val_negativeTorusLink_X_castAdd (i : Fin p) :
    ((negativeTorusLink p q).X (Fin.castAdd q i) : ℕ) = i + q := by
  have : NeZero (p + q) := NeZero.of_pos (Fin.castAdd q i).pos
  rw [negativeTorusLink, finCycle_apply, Fin.val_add, Fin.val_castAdd]
  exact Nat.mod_eq_of_lt (Nat.add_lt_add_right i.isLt q)

/-- Value: the `X` of each of the last `q` columns lies `p` rows below the `O`. -/
theorem val_negativeTorusLink_X_natAdd (i : Fin q) :
    ((negativeTorusLink p q).X (Fin.natAdd p i) : ℕ) = i := by
  have : NeZero (p + q) := NeZero.of_pos (Fin.natAdd p i).pos
  have hi := i.isLt
  rw [negativeTorusLink, finCycle_apply, Fin.val_add, Fin.val_natAdd]
  change (p + (i : ℕ) + q) % (p + q) = i
  rw [show p + (i : ℕ) + q = i + (p + q) by ring, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Going `z` columns along the link from the column `i` leads to the column `i - z * q` modulo
`p + q`. -/
theorem next_zpow_negativeTorusLink (z : ℤ) (i : Fin (p + q)) :
    ((((negativeTorusLink p q).next ^ z) i : ℕ) : ℤ) ≡ i - z * q [ZMOD (p + q : ℕ)] := by
  have : NeZero (p + q) := NeZero.of_pos i.pos
  have h (i : Fin (p + q)) :
      (((negativeTorusLink p q).next⁻¹ i : ℕ) : ℤ) ≡ i + q [ZMOD (p + q : ℕ)] := by
    have e : (negativeTorusLink p q).next⁻¹ i =
        i + ⟨q, Nat.lt_add_of_pos_left (Nat.pos_of_neZero p)⟩ := by
      rw [Diagram.next, mul_inv_rev, inv_inv]
      rfl
    rw [e, Fin.val_add, Int.natCast_mod]
    exact (Int.mod_modEq _ _).trans (by push_cast; rfl)
  induction z with
  | zero => simp
  | succ n ih =>
    have h1 := h ((negativeTorusLink p q).next (((negativeTorusLink p q).next ^ (n : ℤ)) i))
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
    rw [add_comm (n : ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply]
    have h2 := (h1.symm.trans ih).sub_right (q : ℤ)
    rw [add_sub_cancel_right] at h2
    rwa [show (i : ℤ) - (1 + (n : ℤ)) * q = i - n * q - q by ring]
  | pred n ih =>
    have h1 := (h (((negativeTorusLink p q).next ^ (-(n : ℤ))) i)).trans (ih.add_right (q : ℤ))
    rw [show -(n : ℤ) - 1 = -1 + -n by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rwa [show (i : ℤ) - (-1 + -(n : ℤ)) * q = i - -n * q + q by ring]

/-- Value: two columns lie on the same component of the link exactly when they are congruent
modulo `gcd(p, q)`. -/
theorem comp_negativeTorusLink_eq_iff (i j : Fin (p + q)) :
    (negativeTorusLink p q).comp i = (negativeTorusLink p q).comp j ↔
      (i : ℕ) ≡ j [MOD Nat.gcd p q] := by
  have hg : (Nat.gcd p q : ℤ) = Int.gcd (q : ℤ) (p + q : ℕ) := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_add_self_right, Nat.gcd_comm]
  rw [Diagram.comp_eq_comp_iff, ← Int.natCast_modEq_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have h1 := (next_zpow_negativeTorusLink p q z i).of_dvd
      (show (Nat.gcd p q : ℤ) ∣ (p + q : ℕ) from hg ▸ Int.gcd_dvd_right _ _)
    have h2 : (Nat.gcd p q : ℤ) ∣ z * q :=
      Dvd.dvd.mul_left (by exact_mod_cast Nat.gcd_dvd_right p q) z
    exact (h1.trans (Int.modEq_iff_dvd.2 (by simpa using h2))).symm
  · intro h
    obtain ⟨m, hm⟩ := h.symm.dvd
    have hb := Int.gcd_eq_gcd_ab (q : ℤ) (p + q : ℕ)
    rw [← hg] at hb
    refine ⟨m * Int.gcdA q (p + q : ℕ), Fin.ext ?_⟩
    have h1 : ((((negativeTorusLink p q).next ^ (m * Int.gcdA q (p + q : ℕ))) i : ℕ) : ℤ) ≡ j
        [ZMOD (p + q : ℕ)] := by
      refine (next_zpow_negativeTorusLink p q _ i).trans (Int.modEq_iff_dvd.2
        ⟨-(m * Int.gcdB q (p + q : ℕ)), ?_⟩)
      linear_combination (-1 : ℤ) * hm - m * hb
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 h1) (Fin.isLt _) (Fin.isLt _)

/-- Value: the link of the diagram has `gcd(p, q)` components. -/
theorem card_component_negativeTorusLink :
    Fintype.card (negativeTorusLink p q).Component = Nat.gcd p q := by
  have hpos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (Nat.pos_of_neZero p)
  have hle : Nat.gcd p q ≤ p + q :=
    (Nat.gcd_le_left q (Nat.pos_of_neZero p)).trans (Nat.le_add_right p q)
  rw [← Fintype.card_fin (Nat.gcd p q)]
  refine (Fintype.card_of_bijective (f := fun k : Fin (Nat.gcd p q) =>
    (negativeTorusLink p q).comp (Fin.castLE hle k)) ⟨fun k l h => ?_, fun c => ?_⟩).symm
  · exact Fin.ext (((comp_negativeTorusLink_eq_iff p q _ _).1 h).eq_of_lt_of_lt k.isLt l.isLt)
  · induction c using Quotient.inductionOn with
    | h i => exact ⟨⟨i % Nat.gcd p q, Nat.mod_lt _ hpos⟩,
        (comp_negativeTorusLink_eq_iff p q _ _).2 (Nat.mod_modEq _ _)⟩

/-- Two grid diagrams with the same decorations are equal. -/
theorem diagram_ext {n : ℕ} {G H : Diagram n} (hO : ∀ i, G.O i = H.O i) (hX : ∀ i, G.X i = H.X i) :
    G = H := by
  cases G
  cases H
  congr 1
  exacts [Equiv.ext hO, Equiv.ext hX]

/-- Example: `negativeTorusLink 1 1` presents the unknot. -/
theorem presents_unknot : (negativeTorusLink 1 1).Presents Knot.unknot.toSphere := by
  have h : negativeTorusLink 1 1 = Diagram.unknotTwo :=
    diagram_ext (by decide) (by decide)
  rw [h]
  exact ((Diagram.presentsAt_toSphere Diagram.unknotTwo_bijective
    (Diagram.isGridCurve_gridLink _ _ Diagram.unknotTwo_injective)).of_isotopic
    Diagram.isotopic_gridLink_unknotTwo.toSphere).presents

/-- Example: `negativeTorusLink 2 2` presents the Hopf link. -/
theorem presents_hopfLink : (negativeTorusLink 2 2).Presents Knot.hopfLink.toSphere := by
  have h : negativeTorusLink 2 2 = Diagram.hopfFour :=
    diagram_ext (by decide) (by decide)
  rw [h]
  exact ((Diagram.presentsAt_toSphere Diagram.hopfFour_bijective
    (Diagram.isGridCurve_gridLink _ _ Diagram.hopfFour_injective)).of_isotopic
    Diagram.isotopic_gridLink_hopfFour.toSphere).presents

/-- Example: `negativeTorusLink 3 2` presents the left-handed trefoil. -/
theorem presents_leftTrefoil : (negativeTorusLink 3 2).Presents Knot.leftTrefoil.toSphere := by
  have h : negativeTorusLink 3 2 = Diagram.trefoilFive :=
    diagram_ext (by decide) (by decide)
  rw [h]
  exact Diagram.presents_leftTrefoil

/-- Non-example: `negativeTorusLink 2 2` does not present the mirror image of the Hopf link, the
link `T(2, 2)` with linking number `1`. -/
theorem not_presents_mirror_hopfLink :
    ¬ (negativeTorusLink 2 2).Presents Knot.hopfLink.mirror.toSphere := by
  intro h
  obtain ⟨σ, hσ⟩ := h.equivalent presents_hopfLink
  have h1 := hσ.sphereLinkingNumber_eq 0 1
  rw [Knot.Link.sphereLinkingNumber_reindex, Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.sphereLinkingNumber_toSphere,
    Knot.Link.linkingNumber_mirror_hopfLink (fun e => absurd (σ.injective e) (by decide)),
    Knot.Link.linkingNumber_hopfLink (by decide)] at h1
  norm_num at h1

end TorusLinkSanity

end Published.Grid
