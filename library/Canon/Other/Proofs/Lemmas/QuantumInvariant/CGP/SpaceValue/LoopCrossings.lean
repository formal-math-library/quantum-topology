import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.DrawingCrossings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopShift

/-!
# The phase of a shifted component, by its crossings

For a shift `k • δ` the phase of a diagram is an exponential linear in the signed degrees of the
strands over the shifted ones. For integral weights with balance at the coupons, the signed
crossings of `δ` under `w` are those of `w` under `δ`, and so half of the mixed term of the
exponent of the diagram.

## Main definitions

* `Canon.UnrolledWeightModule.underTerm`, `Canon.UnrolledWeightModule.underDegree`
* `Canon.UnrolledWeightModule.turnTerm`

## Main results

* `Canon.UnrolledWeightModule.shiftPhase_mul_eq_exp`
* `Canon.UnrolledWeightModule.sum_underTerm_comm`
* `Canon.UnrolledWeightModule.sliceExponent_add`
-/

noncomputable section

open Complex
open scoped Real

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle Skein.RibbonLinking

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The signed weight `w` of the upper strand times the weight `δ` of the lower one. -/
def underTerm (δ w : κ → ℤ) : Generator κ Coupon → ℤ
  | .crossing a b true => endWinding δ b * endWinding w a
  | .crossing a b false => -(endWinding δ a * endWinding w b)
  | _ => 0

/-- The signed degree `g` of the upper strand times the weight `δ` of the lower one. -/
def underDegree (δ : κ → ℤ) (g : κ → ℂ) : Generator κ Coupon → ℂ
  | .crossing a b true => endWinding δ b * endDegree g a
  | .crossing a b false => -(endWinding δ a * endDegree g b)
  | _ => 0

/-- The weight `δ` of an extremum that runs to the right. -/
def turnTerm (δ : κ → ℤ) : Generator κ Coupon → ℤ
  | .cup (c, false) => δ c
  | .cap (c, true) => δ c
  | _ => 0

lemma endWinding_eq_endWeight (δ : κ → ℤ) : ∀ a : TangleEnd κ, endWinding δ a = endWeight δ a
  | (_, true) => rfl
  | (_, false) => rfl

lemma endWinding_smul (k : ℤ) (δ : κ → ℤ) : ∀ a : TangleEnd κ,
    endWinding (fun c => k * δ c) a = k * endWinding δ a
  | (_, true) => rfl
  | (_, false) => by simp [endWinding]

/-- The degrees of ends are linear in the degrees. -/
lemma endDegree_eq_sum {ι : Type*} (t : Finset ι) (a : ι → ℂ) (w : ι → κ → ℤ) {g : κ → ℂ}
    (hg : ∀ c, g c = ∑ j ∈ t, a j * w j c) :
    ∀ x : TangleEnd κ, endDegree g x = ∑ j ∈ t, a j * endWinding (w j) x
  | (c, true) => hg c
  | (c, false) => by simp [endDegree, endWinding, hg c, Finset.sum_neg_distrib]

/-- The signed degrees over the shifted strands are linear in the degrees. -/
lemma underDegree_eq_sum (δ : κ → ℤ) {ι : Type*} (t : Finset ι) (a : ι → ℂ) (w : ι → κ → ℤ)
    {g : κ → ℂ} (hg : ∀ c, g c = ∑ j ∈ t, a j * w j c) :
    ∀ x : Generator κ Coupon, underDegree δ g x = ∑ j ∈ t, a j * underTerm δ (w j) x
  | .crossing x y true => by
    simp only [underDegree, underTerm, endDegree_eq_sum t a w hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  | .crossing x y false => by
    simp only [underDegree, underTerm, endDegree_eq_sum t a w hg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  | .cup _ => by simp [underDegree, underTerm]
  | .cap _ => by simp [underDegree, underTerm]
  | .coupon _ => by simp [underDegree, underTerm]

variable (r : ℕ) [r.AtLeastTwo]

/-- The factor of an elementary tangle under a shift `k • δ`. -/
lemma generatorPhase_mul_eq_exp (k : ℤ) (δ : κ → ℤ) (g : κ → ℂ) :
    ∀ x : Generator κ Coupon, generatorPhase r (fun c => k * δ c) g x =
      exp (π * I * (k * underDegree δ g x + (k : ℂ) ^ 2 * r / 2 * underTerm δ δ x +
        k * ((r : ℂ) - 1) * turnTerm δ x)) := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hturn : ∀ c, qPow r (((k * δ c : ℤ) : ℂ) * r) ^ (r - 1) =
      exp (π * I * (k * ((r : ℂ) - 1) * (δ c : ℂ))) := fun c => by
    rw [qPow, ← exp_nat_mul, Nat.cast_sub (le_trans (by norm_num) (Nat.AtLeastTwo.prop (n := r)))]
    congr 1
    push_cast
    field_simp
  rintro (⟨a, b, _ | _⟩ | ⟨c, _ | _⟩ | ⟨c, _ | _⟩ | box)
  case crossing.false =>
    simp only [generatorPhase, underDegree, underTerm, turnTerm, endWinding_smul, qPow]
    congr 1
    push_cast
    field_simp
    ring
  case crossing.true =>
    simp only [generatorPhase, underDegree, underTerm, turnTerm, endWinding_smul, qPow]
    congr 1
    push_cast
    field_simp
    ring
  all_goals simp [generatorPhase, underDegree, underTerm, turnTerm]
  all_goals simpa using hturn c

/-- **The phase of a shift `k • δ`.** -/
theorem shiftPhase_mul_eq_exp (k : ℤ) (δ : κ → ℤ) (g : κ → ℂ) (w : List (Slice κ Coupon)) :
    shiftPhase r (fun c => k * δ c) g w =
      exp (π * I * (k * (w.map fun x => underDegree δ g x.gen).sum +
        (k : ℂ) ^ 2 * r / 2 * ((w.map fun x => underTerm δ δ x.gen).sum : ℤ) +
        k * ((r : ℂ) - 1) * ((w.map fun x => turnTerm δ x.gen).sum : ℤ))) := by
  induction w with
  | nil => simp [shiftPhase]
  | cons x w ih =>
    rw [shiftPhase] at ih ⊢
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, generatorPhase_mul_eq_exp, ← exp_add]
    congr 1
    push_cast
    ring

variable {r}

/-- The sum over the pairs of ends on a line, in their order, of the antisymmetrised weights. -/
def linePairing (δ w : κ → ℤ) : List (TangleEnd κ) → ℤ
  | [] => 0
  | a :: s => endWinding δ a * endsWinding w s - endWinding w a * endsWinding δ s +
      linePairing δ w s

lemma linePairing_append (δ w : κ → ℤ) (s s' : List (TangleEnd κ)) :
    linePairing δ w (s ++ s') = linePairing δ w s + linePairing δ w s' +
      (endsWinding δ s * endsWinding w s' - endsWinding w s * endsWinding δ s') := by
  induction s with
  | nil => simp [linePairing, endsWinding]
  | cons a s ih =>
    simp only [List.cons_append, linePairing, endsWinding, endsWinding_append, ih]
    ring

variable (δ w : κ → ℤ)

/-- An elementary tangle changes the pairing of a line by twice the difference of the two ways of
crossing under. -/
lemma linePairing_gen (hδ : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
      linePairing δ w t = linePairing δ w s) :
    ∀ x : Generator κ Coupon, linePairing δ w x.tgt - linePairing δ w x.src =
      2 * (underTerm δ w x - underTerm w δ x)
  | .crossing a b o => by
    cases o <;> simp [Generator.src, Generator.tgt, linePairing, endsWinding, underTerm] <;> ring
  | .cup a => by
    simp [Generator.src, Generator.tgt, linePairing, endsWinding, underTerm, endWinding_flip]
    ring
  | .cap a => by
    simp [Generator.src, Generator.tgt, linePairing, endsWinding, underTerm, endWinding_flip]
    ring
  | .coupon box => by simp [Generator.src, Generator.tgt, underTerm, hδ box]

/-- Along a path the pairing of the line changes by twice the difference. -/
lemma linePairing_path
    (hcoupon : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → linePairing δ w t = linePairing δ w s ∧
      endsWinding δ s = endsWinding δ t ∧ endsWinding w s = endsWinding w t) :
    ∀ {s t : List (TangleEnd κ)} {p : List (Slice κ Coupon)}, IsPath s p t →
      linePairing δ w t - linePairing δ w s =
        2 * (p.map fun x => underTerm δ w x.gen - underTerm w δ x.gen).sum
  | _, _, [], h => by simp [show _ = _ from h]
  | _, t, x :: p, h => by
    rw [← h.1, List.map_cons, List.sum_cons, mul_add, ← linePairing_path hcoupon h.2,
      ← linePairing_gen δ w (fun _ _ b => (hcoupon b).1) x.gen]
    simp only [Slice.src, Slice.tgt, linePairing_append, endsWinding_append,
      endsWinding_gen (fun _ _ b => (hcoupon b).2.1) x.gen,
      endsWinding_gen (fun _ _ b => (hcoupon b).2.2) x.gen]
    ring

/-- A coupon without weight `δ` keeps the pairing of the line. -/
lemma linePairing_eq_zero : ∀ {s : List (TangleEnd κ)}, (∀ a ∈ s, δ a.1 = 0) →
    linePairing δ w s = 0 ∧ endsWinding δ s = 0
  | [], _ => ⟨rfl, rfl⟩
  | a :: s, h => by
    obtain ⟨ha, hs⟩ := List.forall_mem_cons.1 h
    obtain ⟨h₁, h₂⟩ := linePairing_eq_zero hs
    simp [linePairing, endsWinding, h₁, h₂, endWinding_eq_zero ha]

/-- **In a closed diagram the weights `δ` cross under `w` as `w` under `δ`.** -/
theorem sum_underTerm_comm
    (hcoupon : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
      (∀ a ∈ s ++ t, δ a.1 = 0) ∧ endsWinding w s = endsWinding w t)
    (d : SlicedTangle κ Coupon [] []) :
    (d.slices.map fun x => underTerm δ w x.gen).sum =
      (d.slices.map fun x => underTerm w δ x.gen).sum := by
  have key := linePairing_path δ w (fun s t b => by
    obtain ⟨hδ, hw⟩ := hcoupon b
    obtain ⟨h₁, h₂⟩ := linePairing_eq_zero δ w fun a ha => hδ a (List.mem_append_left _ ha)
    obtain ⟨h₃, h₄⟩ := linePairing_eq_zero δ w fun a ha => hδ a (List.mem_append_right _ ha)
    exact ⟨h₃.trans h₁.symm, h₂.trans h₄.symm, hw⟩) d.isPath
  have hsub : (d.slices.map fun x => underTerm δ w x.gen - underTerm w δ x.gen).sum =
      (d.slices.map fun x => underTerm δ w x.gen).sum -
        (d.slices.map fun x => underTerm w δ x.gen).sum := by
    induction d.slices with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  simp only [sub_self] at key
  omega

/-- The exponent of a slice for a sum of weights. -/
theorem sliceExponent_add (x : Slice κ Coupon) :
    sliceExponent (δ + w) x = sliceExponent δ x + sliceExponent w x +
      (underTerm δ w x.gen + underTerm w δ x.gen) := by
  obtain ⟨l, gen, r'⟩ := x
  rcases gen with ⟨⟨a, _ | _⟩, ⟨b, _ | _⟩, _ | _⟩ | _ | _ | _ <;>
    simp [sliceExponent, underTerm, endWeight, endWinding, Pi.add_apply] <;> ring

/-- The exponent of a slice is the term of a weight under itself. -/
theorem sliceExponent_eq_underTerm (x : Slice κ Coupon) :
    sliceExponent δ x = underTerm δ δ x.gen := by
  obtain ⟨l, gen, r'⟩ := x
  rcases gen with ⟨a, b, _ | _⟩ | _ | _ | _ <;>
    simp [sliceExponent, underTerm, endWinding_eq_endWeight, mul_comm]

end Canon.UnrolledWeightModule

end
