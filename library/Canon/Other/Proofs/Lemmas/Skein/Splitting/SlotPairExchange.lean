import Canon.Other.Proofs.Lemmas.Skein.Splitting.EdgeSwap
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPair

/-!
# Sums over the signs at two ends on a cut

Summed over the signs of the two ends against the values of a small arc, two strands at an edge are
a multiple of the turnback. Hence in two slots the crossed strands in one and the straight in the
other have, summed over the common signs, the same value as with the slots' rôles exchanged.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet edgeChords risingChords turnedArc)
open BigonSkeinAlgebra (capValue)

/-- Two strands in the right order at the edge with the signs `h` above and `l` below. -/
def edgePart (bl bt : ℝ) (h l : ℤˣ) : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ![h, l] ![1, 1]

/-- Two strands in the other order at the edge with the signs `h` above and `l` below. -/
def risingPart (bl bt : ℝ) (h l : ℤˣ) : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (risingChords bl bt) ![l, h] ![1, 1]

/-- Two strands turned back short of the edge. -/
def turnPart (bl bt : ℝ) : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (turnedArc bl bt) (fun _ => 1) fun _ => 1

/-- The parts in two slots, `X` in the slot `s` and `Y` in the other. -/
def sides (s : Bool) (X Y : Part) : Bool → Part := Function.update (fun _ => Y) s X

/-- The part in the named slot. -/
@[simp] lemma sides_self (s : Bool) (X Y : Part) : sides s X Y s = X := update_self ..

/-- The part in the other slot. -/
@[simp] lemma sides_not (s : Bool) (X Y : Part) : sides s X Y (!s) = Y :=
  update_of_ne (by simp) ..

/-- Replacing the part in the named slot. -/
lemma update_sides (s : Bool) (X X' Y : Part) :
    Function.update (sides s X Y) s X' = sides s X' Y := update_idem ..

/-- Replacing the part in the other slot. -/
lemma update_sides_not (s : Bool) (X Y Y' : Part) :
    Function.update (sides s X Y) (!s) Y' = sides s X Y' :=
  funext fun t => by cases s <;> cases t <;> rfl

variable {R : Type*} [CommRing R]

/-- The scalar of the turnback in the weighted sum of two strands in the right order. -/
lemma capValue_sum_identities (u : Rˣ) :
    (↑u⁻¹ : R) + -(↑u⁻¹ : R) ^ 5 * (u : R) ^ 4 = 0 ∧
      -(↑u⁻¹ : R) ^ 5 * (↑u⁻¹ : R) = -(↑u⁻¹ : R) ^ 6 ∧
      (↑(u ^ 2)⁻¹ : R) * -(↑u⁻¹ : R) ^ 6 + ((u ^ 2 : Rˣ) : R) *
        ((↑u⁻¹ : R) ^ 2 + ((↑u⁻¹ : R) ^ 5) ^ 2) = 1 := by
  have h : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  set x := (u : R)
  set y := (↑u⁻¹ : R)
  refine ⟨?_, by ring, ?_⟩
  · linear_combination (-y * (x * y + 1) * ((x * y) ^ 2 + 1)) * h
  · linear_combination ((x * y + 1) * (y ^ 8 + 1)) * h

/-- A sum weighted by the values of a small arc has two terms. -/
lemma sum_capValue_smul {V : Type*} [AddCommMonoid V] [Module R V] (u : Rˣ) (f : ℤˣ → ℤˣ → V) :
    ∑ a : ℤˣ, ∑ b : ℤˣ, (capValue u a b : R) • f a b =
      (↑u⁻¹ : R) • f 1 (-1) + -(↑u⁻¹ : R) ^ 5 • f (-1) 1 := by
  simp [UnitsInt.univ, capValue, show (-1 : ℤˣ) ≠ 1 by decide,
    show (1 : ℤˣ) ≠ -1 by decide]

variable {κ : Type*} [DecidableEq κ] {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanHalfSpace 2) (M k)] [∀ k, IsManifold (𝓡∂ 2) ∞ (M k)]
  [∀ k, T2Space (M k)] {o : ∀ k, ManifoldOrientation (𝓡∂ 2) (M k)} {D : SlotPair o} {u : Rˣ}
  {bl bt bl' bt' : ℝ} {s : Bool} {h l h' l' : ℤˣ} {P : Bool → Part}
  {T : ∀ k, StatedTangle (M k)}

namespace SlotPair

omit [∀ k, T2Space (M k)] in
/-- Other signs on strands in the right order. -/
lemma exists_filled_edgePart (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    (hT : D.IsFilled P T) (hs : P s = edgePart bl bt h l) (h' l' : ℤˣ) :
    ∃ T', D.IsFilled (Function.update P s (edgePart bl bt h' l')) T' := by
  obtain ⟨T', hT', -⟩ := (hT.outlet hs).exists_restate
    (Bigon.isPairPart_edgeChords hl ht hne).isStripTangle ![h', l'] ![1, 1]
  exact ⟨_, hT.update hT'⟩

omit [∀ k, T2Space (M k)] in
/-- Other signs on strands in the other order. -/
lemma exists_filled_risingPart (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    (hT : D.IsFilled P T) (hs : P s = risingPart bl bt h l) (h' l' : ℤˣ) :
    ∃ T', D.IsFilled (Function.update P s (risingPart bl bt h' l')) T' := by
  obtain ⟨T', hT', -⟩ := (hT.outlet hs).exists_restate
    (Bigon.isPairPart_risingChords hl ht hne).isStripTangle ![l', h'] ![1, 1]
  exact ⟨_, hT.update hT'⟩

/-- Strands in the other order are a combination of strands in the right order and a turnback. -/
lemma value_risingPart (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    (hT : D.IsFilled P T) (hs : P s = risingPart bl bt h l) :
    (∃ T', D.IsFilled (Function.update P s (edgePart bl bt h l)) T') ∧
    (∃ T', D.IsFilled (Function.update P s (turnPart bl bt)) T') ∧
    D.value u P = (↑(u ^ 2)⁻¹ : R) • D.value u (Function.update P s (edgePart bl bt h l)) +
      (((u ^ 2 : Rˣ) : R) * capValue u h l) • D.value u (Function.update P s (turnPart bl bt)) := by
  obtain ⟨β, γ, hβ, hγ, he⟩ := (hT.outlet hs).exists_mk_risingChords (u := u) hl ht hne
  exact ⟨⟨_, hT.update hβ⟩, ⟨_, hT.update hγ⟩, value_relation hT hβ hγ he⟩

/-- Summed against the values of a small arc, strands in the right order are the turnback times
`-u⁻⁶`. -/
theorem sum_edgePart (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    (hT : D.IsFilled P T) (hs : P s = edgePart bl bt h l) :
    (∃ T', D.IsFilled (Function.update P s (turnPart bl bt)) T') ∧
    ∑ a : ℤˣ, ∑ b : ℤˣ, (capValue u a b : R) •
        D.value u (Function.update P s (edgePart bl bt a b)) =
      -(↑u⁻¹ : R) ^ 6 • D.value u (Function.update P s (turnPart bl bt)) := by
  obtain ⟨Tm, hTm⟩ := exists_filled_edgePart hl ht hne hT hs (-1) 1
  obtain ⟨Tp, hTp⟩ := exists_filled_edgePart hl ht hne hT hs 1 (-1)
  have hp : (D.outlet (Function.update P s (edgePart bl bt (-1) 1)) s).IsFilled
      (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ![1, -1] ![1, 1] (Tp (D.place s)) := by
    have := hTp.outlet (s := s) (update_self ..)
    simpa [SlotPair.outlet, update_of_ne] using this
  have hm := hTm.outlet (s := s) (update_self ..)
  obtain ⟨γ, hγ, he⟩ := hm.exists_mk_edgeChords (u := u) hl ht hne hp
  refine ⟨⟨_, by simpa [update_idem, turnPart] using hTm.update hγ⟩, ?_⟩
  have hv := value_relation hTm hp hγ he
  simp only [update_idem] at hv
  rw [sum_capValue_smul, hv]
  simp only [turnPart, edgePart, smul_add, smul_smul]
  obtain ⟨e1, e2, -⟩ := capValue_sum_identities u
  rw [← add_assoc, ← add_smul, e1, zero_smul, zero_add, e2]

/-- Summed against the values of a small arc, strands in the other order are the turnback. -/
theorem sum_risingPart (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    (hT : D.IsFilled P T) (hs : P s = risingPart bl bt h l) :
    ∑ a : ℤˣ, ∑ b : ℤˣ, (capValue u a b : R) •
        D.value u (Function.update P s (risingPart bl bt a b)) =
      D.value u (Function.update P s (turnPart bl bt)) := by
  have key : ∀ a b, (∃ T', D.IsFilled (Function.update P s (edgePart bl bt a b)) T') ∧
      D.value u (Function.update P s (risingPart bl bt a b)) =
        (↑(u ^ 2)⁻¹ : R) • D.value u (Function.update P s (edgePart bl bt a b)) +
          (((u ^ 2 : Rˣ) : R) * capValue u a b) •
            D.value u (Function.update P s (turnPart bl bt)) := fun a b => by
    obtain ⟨T', hT'⟩ := exists_filled_risingPart hl ht hne hT hs a b
    obtain ⟨he, -, hv⟩ := value_risingPart (u := u) hl ht hne hT' (update_self ..)
    simp only [update_idem] at he hv
    exact ⟨he, hv⟩
  obtain ⟨T₁, hT₁⟩ := (key 1 1).1
  have hE := (sum_edgePart (u := u) hl ht hne hT₁ (update_self ..)).2
  simp only [update_idem] at hE
  simp only [(key _ _).2, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [show ∑ a : ℤˣ, ∑ b : ℤˣ, ((capValue u a b : R) * (↑(u ^ 2)⁻¹ : R)) •
      D.value u (Function.update P s (edgePart bl bt a b)) =
      (↑(u ^ 2)⁻¹ : R) • ∑ a : ℤˣ, ∑ b : ℤˣ, (capValue u a b : R) •
        D.value u (Function.update P s (edgePart bl bt a b)) by
    simp only [Finset.smul_sum, smul_smul, mul_comm]]
  rw [hE, smul_smul, ← add_smul]
  conv_rhs => rw [← one_smul R (D.value u (Function.update P s (turnPart bl bt)))]
  congr 1
  obtain ⟨-, -, e3⟩ := capValue_sum_identities u
  have hsum := sum_capValue_smul u fun a b => (((u ^ 2 : Rˣ) : R) * capValue u a b)
  simp only [smul_eq_mul] at hsum
  rw [hsum]
  simp [capValue, show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide] at e3 ⊢
  linear_combination e3

/-- Crossed strands in one slot and straight ones in the other have, summed over the common signs,
the same value as straight strands in the first and crossed ones in the second. -/
theorem sum_exchange (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt)
    (hl' : bl' ∈ Ioo (0 : ℝ) 1) (ht' : bt' ∈ Ioo (0 : ℝ) 1) (hne' : bl' ≠ bt')
    {T' : ∀ k, StatedTangle (M k)}
    (hT : D.IsFilled (sides s (risingPart bl bt h l) (edgePart bl' bt' h l)) T)
    (hT' : D.IsFilled (sides s (edgePart bl bt h' l') (risingPart bl' bt' h' l')) T') :
    ∑ a : ℤˣ, ∑ b : ℤˣ, D.value u (sides s (risingPart bl bt a b) (edgePart bl' bt' a b)) =
      ∑ a : ℤˣ, ∑ b : ℤˣ,
        (D.value u (sides s (edgePart bl bt a b) (risingPart bl' bt' a b)) :
          ⨂[R] k, StatedSkeinAlgebra (o k) u) := by
  -- both fillings with any signs
  have hRE : ∀ a b c d, ∃ T, D.IsFilled (sides s (risingPart bl bt a b) (edgePart bl' bt' c d)) T :=
    fun a b c d => by
      obtain ⟨T₁, h₁⟩ := exists_filled_risingPart hl ht hne hT (sides_self ..) a b
      rw [update_sides] at h₁
      obtain ⟨T₂, h₂⟩ := exists_filled_edgePart hl' ht' hne' h₁ (s := !s) (sides_not ..) c d
      exact ⟨T₂, by rwa [update_sides_not] at h₂⟩
  have hER : ∀ a b c d, ∃ T, D.IsFilled (sides s (edgePart bl bt a b) (risingPart bl' bt' c d)) T :=
    fun a b c d => by
      obtain ⟨T₁, h₁⟩ := exists_filled_edgePart hl ht hne hT' (sides_self ..) a b
      rw [update_sides] at h₁
      obtain ⟨T₂, h₂⟩ := exists_filled_risingPart hl' ht' hne' h₁ (s := !s) (sides_not ..) c d
      exact ⟨T₂, by rwa [update_sides_not] at h₂⟩
  have hL : ∀ a b, (∃ T, D.IsFilled (sides s (turnPart bl bt) (edgePart bl' bt' a b)) T) ∧
      D.value u (sides s (risingPart bl bt a b) (edgePart bl' bt' a b)) =
        (↑(u ^ 2)⁻¹ : R) • D.value u (sides s (edgePart bl bt a b) (edgePart bl' bt' a b)) +
          (((u ^ 2 : Rˣ) : R) * capValue u a b) •
            D.value u (sides s (turnPart bl bt) (edgePart bl' bt' a b)) := fun a b => by
    obtain ⟨T₁, h₁⟩ := hRE a b a b
    obtain ⟨-, h₂, hv⟩ := value_risingPart (u := u) hl ht hne h₁ (sides_self ..)
    simp only [update_sides] at h₂ hv
    exact ⟨h₂, hv⟩
  have hR : ∀ a b, (∃ T, D.IsFilled (sides s (edgePart bl bt a b) (turnPart bl' bt')) T) ∧
      D.value u (sides s (edgePart bl bt a b) (risingPart bl' bt' a b)) =
        (↑(u ^ 2)⁻¹ : R) • D.value u (sides s (edgePart bl bt a b) (edgePart bl' bt' a b)) +
          (((u ^ 2 : Rˣ) : R) * capValue u a b) •
            D.value u (sides s (edgePart bl bt a b) (turnPart bl' bt')) := fun a b => by
    obtain ⟨T₁, h₁⟩ := hER a b a b
    obtain ⟨-, h₂, hv⟩ := value_risingPart (u := u) hl' ht' hne' h₁ (s := !s) (sides_not ..)
    simp only [update_sides_not] at h₂ hv
    exact ⟨h₂, hv⟩
  obtain ⟨TL, hTL⟩ := (hL 1 1).1
  obtain ⟨TR, hTR⟩ := (hR 1 1).1
  have eL := (sum_edgePart (u := u) hl' ht' hne' hTL (s := !s) (sides_not ..)).2
  have eR := (sum_edgePart (u := u) hl ht hne hTR (sides_self ..)).2
  simp only [update_sides_not] at eL
  simp only [update_sides] at eR
  simp only [(hL _ _).2, (hR _ _).2, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  rw [eL, eR]

end SlotPair

end Canon.Skein.Splitting

end
