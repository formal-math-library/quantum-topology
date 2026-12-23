import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FormalWords

/-!
# Decorations of a diagram as sums of elementary tensors

For labels in any algebra: when the element at each crossing is a sum of elementary tensors, the
decoration of a diagram is the sum, over the choices of a summand at every crossing, of the
elementary tensors of the resulting words.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace

universe u

variable {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
  (leg : Bool → H →ₗ[k] TensorAlgebra k H) (cross : Bool → H ⊗[k] H)
  {κ : Type u} (cup cap : TangleEnd κ → TensorAlgebra k H) {s : List (TangleEnd κ)}

/-- A crossing element that is a sum of elementary tensors, on an elementary tensor of words. -/
lemma putLegs_sum_elementary {n : ℕ} {ι : Type*} (i j : Fin n) (upi upj : Bool) (S : Finset ι)
    (x y : ι → H) (f : Fin n → TensorAlgebra k H) :
    putLegs k leg i j upi upj (∑ e ∈ S, x e ⊗ₜ y e) (PiTensorProduct.tprod k f) =
      ∑ e ∈ S, PiTensorProduct.tprod k
        (let g := Function.update f j
          (if upj then leg upj (y e) * f j else f j * leg upj (y e))
        Function.update g i (if upi then leg upi (x e) * g i else g i * leg upi (x e))) := by
  simp [map_sum, putLegs, putBead_tprod]

/-- A minimum on an elementary tensor of words. -/
lemma addCup_elementary (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H) :
    BeadCalculus.addCup cup l r a p (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (Fin.snoc f (cup a) : Fin (p.numPieces + 1) → _) :=
  appendPiece_tprod k _ f

/-- The words after a crossing whose first leg is `x` and second leg `y`. -/
def legWords (l r : List (TangleEnd κ)) (a b : TangleEnd κ) (o : Bool) (x y : H)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H) :
    Fin p.numPieces → TensorAlgebra k H :=
  let i := p.top (middle l [a, b] r ⟨0, by simp⟩)
  let j := p.top (middle l [a, b] r ⟨1, by simp⟩)
  let put (g : Fin p.numPieces → TensorAlgebra k H) (i : Fin p.numPieces) (up : Bool) (z : H) :=
    Function.update g i (if up then leg up z * g i else g i * leg up z)
  if o then put (put f i a.2 y) j b.2 x else put (put f j b.2 y) i a.2 x

/-- A crossing on an elementary tensor of words. -/
lemma addCrossing_elementary {ι : Type*} (S : Finset ι) (x y : ι → H) (l r : List (TangleEnd κ))
    (a b : TangleEnd κ) (o : Bool) (hxy : cross o = ∑ e ∈ S, x e ⊗ₜ[k] y e)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H) :
    BeadCalculus.addCrossing leg cross l r a b o p (PiTensorProduct.tprod k f) =
      ∑ e ∈ S, PiTensorProduct.tprod k (legWords leg l r a b o (x e) (y e) p f) := by
  cases o
  · exact (congrArg (fun z => putLegs k leg _ _ a.2 b.2 z (PiTensorProduct.tprod k f)) hxy).trans
      (putLegs_sum_elementary leg _ _ _ _ S x y f)
  · exact (congrArg (fun z => putLegs k leg _ _ b.2 a.2 z (PiTensorProduct.tprod k f)) hxy).trans
      (putLegs_sum_elementary leg _ _ _ _ S x y f)

/-- The words after a maximum. -/
def capWords (l r : List (TangleEnd κ)) (a : TangleEnd κ) (c : TensorAlgebra k H) :
    ∀ p : StrandTrace s (l ++ ([a, a.flip] ++ r)), (Fin p.numPieces → TensorAlgebra k H) →
      Fin (p.addCap l r a).numPieces → TensorAlgebra k H
  | ⟨0, top, _⟩, _ => (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bottom⟩, f =>
    let i := top (middle l [a, a.flip] r ⟨0, by simp⟩)
    let j := top (middle l [a, a.flip] r ⟨1, by simp⟩)
    if h : i = j then
      Function.update f i (c * f i) ∘ Fin.cast (by rw [StrandTrace.addCap, dif_pos h])
    else
      Function.update (f ∘ j.succAbove) (absorb i j h i)
          (if a.2 then f j * c * f (j.succAbove (absorb i j h i))
           else f (j.succAbove (absorb i j h i)) * (c * f j)) ∘
        Fin.cast (by rw [StrandTrace.addCap, dif_neg h])

/-- A maximum on an elementary tensor of words. -/
lemma addCap_elementary (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    ∀ (p : StrandTrace s (l ++ ([a, a.flip] ++ r))) (f : Fin p.numPieces → TensorAlgebra k H),
      BeadCalculus.addCap cap l r a p (PiTensorProduct.tprod k f) =
        PiTensorProduct.tprod k (capWords l r a (cap a) p f)
  | ⟨0, top, _⟩, _ => (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bottom⟩, f => by
    simp only [BeadCalculus.addCap, capWords]
    split_ifs <;> simp_all [putBead_tprod, recount_tprod, joinPieces_tprod]

variable {ι : Type*} (S : Bool → Finset ι) (x y : Bool → ι → H)

/-- The decorations as a sum over the choices of an index at every crossing. -/
def labelSum (leg : Bool → H →ₗ[k] TensorAlgebra k H) (cup cap : TangleEnd κ → TensorAlgebra k H)
    (S : Bool → Finset ι) (x y : Bool → ι → H) :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
    (p : StrandTrace s t), (Fin p.numPieces → TensorAlgebra k H) →
      Words k H (StrandTrace.addWord w h p)
  | _, _, [], h, p, f => PiTensorProduct.tprod k (f ∘ Fin.cast (by cases h; rfl))
  | _, _, ⟨l, .crossing a b o, r⟩ :: w, h, p, f =>
    let q : StrandTrace s (Slice.src (Coupon := NoCoupon κ) ⟨l, .crossing a b o, r⟩) := h.1.symm ▸ p
    ∑ e ∈ S o, labelSum leg cup cap S x y w h.2 (StrandTrace.addCrossing l r a b q)
      (legWords leg l r a b o (x o e) (y o e) q
      (f ∘ Fin.cast (by obtain ⟨h, -⟩ := h; cases h; rfl)))
  | _, _, ⟨l, .cup a, r⟩ :: w, h, p, f =>
    let q : StrandTrace s (Slice.src (Coupon := NoCoupon κ) ⟨l, .cup a, r⟩) := h.1.symm ▸ p
    labelSum leg cup cap S x y w h.2 (StrandTrace.addCup l r a q)
      (Fin.snoc (f ∘ Fin.cast (by obtain ⟨h, -⟩ := h; cases h; rfl)) (cup a) :
        Fin (q.numPieces + 1) → _)
  | _, _, ⟨l, .cap a, r⟩ :: w, h, p, f =>
    let q : StrandTrace s (Slice.src (Coupon := NoCoupon κ) ⟨l, .cap a, r⟩) := h.1.symm ▸ p
    labelSum leg cup cap S x y w h.2 (StrandTrace.addCap l r a q) (capWords l r a (cap a) q
      (f ∘ Fin.cast (by obtain ⟨h, -⟩ := h; cases h; rfl)))
  | _, _, ⟨_, .coupon box, _⟩ :: _, _, _, _ => nomatch box

/-- The decoration of a word of slices is the sum over the choices at the crossings. -/
lemma addWord_elementary (hxy : ∀ o, cross o = ∑ e ∈ S o, x o e ⊗ₜ[k] y o e) :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      (p : StrandTrace s t) (f : Fin p.numPieces → TensorAlgebra k H),
      BeadCalculus.addWord leg cross cup cap w h p (PiTensorProduct.tprod k f) =
        labelSum leg cup cap S x y w h p f := by
  intro t u w
  induction w generalizing t with
  | nil =>
    intro h p f
    simp only [BeadCalculus.addWord, labelSum, recount_tprod]
  | cons z w ih =>
    obtain ⟨l, g, r⟩ := z
    intro h p f
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    cases g with
    | crossing a b o =>
      simp only [labelSum]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun e _ => ih h₂ _ _)
      refine Eq.trans (congrArg (BeadCalculus.addWord leg cross cup cap w h₂ _) ?_) (map_sum _ _ _)
      refine (congrArg (BeadCalculus.addCrossing leg cross l r a b o p)
        (recount_tprod k rfl f)).trans ?_
      exact addCrossing_elementary leg cross (S o) (x o) (y o) l r a b o (hxy o) p _
    | cup a =>
      simp only [labelSum]
      refine Eq.trans (congrArg (BeadCalculus.addWord leg cross cup cap w h₂ _) ?_) (ih h₂ _ _)
      refine (congrArg (BeadCalculus.addCup cup l r a p) (recount_tprod k rfl f)).trans ?_
      exact addCup_elementary cup l r a p _
    | cap a =>
      simp only [labelSum]
      refine Eq.trans (congrArg (BeadCalculus.addWord leg cross cup cap w h₂ _) ?_) (ih h₂ _ _)
      refine (congrArg (BeadCalculus.addCap cap l r a p) (recount_tprod k rfl f)).trans ?_
      exact addCap_elementary cap l r a p _
    | coupon box => exact nomatch box

end Canon.BeadCalculus

end
