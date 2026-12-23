import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison.SlideValue

/-!
# The value of a model link as a sum over the colours of its components

The strands of the model of a Seifert manifold have different labels, so no crossing is a self
crossing: the value in given colours is the sum over the weights of the coefficients, the twists
to the framings of the model and the coloured numbers of the model braid.

## Main results

* `Canon.CartanDatum.IsLinkColourValue.eq_sum_of_isSeifertModel`
* `Canon.CartanDatum.IsLinkColourValue.eq_sum_levelWeights_of_isSeifertModel`
-/

noncomputable section

open Finset

namespace Canon

namespace BraidWord

variable {n : ℕ} {κ M : Type*} [AddCommGroup M]

/-- With all strands labelled differently, the crossings carry only values of different labels. -/
theorem crossingLabelSum_eq_zero_of_injective {G : κ → κ → M} (hG : ∀ a b, a ≠ b → G a b = 0) :
    ∀ (w : BraidWord n) {v : Fin n → κ}, Function.Injective v → crossingLabelSum G w v = 0
  | [], _, _ => rfl
  | l :: w, v, hv => by
    rw [crossingLabelSum, hG _ _ (hv.ne (left_ne_right l.1)), smul_zero, zero_add]
    exact crossingLabelSum_eq_zero_of_injective hG w (hv.comp (Equiv.injective _))

end BraidWord

namespace CartanDatum

open LusztigSpecialisation BraidGroup

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}

open scoped Classical in
/-- The value of a model link is the sum over the weights of its components of the coefficients,
the twists to the framings and the coloured numbers of the model braid. -/
theorem IsLinkColourValue.eq_sum_of_isSeifertModel (hD : D.IsFiniteType) {L : SpatialFramedLink}
    {cs : List (List ℤ)} {h : ℕ} {e : Fin (seifertStrands cs h) ≃ Fin L.numComponents}
    (hL : L.IsSeifertModel cs h e) {C : Fin L.numComponents → Colour I ℂ} {x : ℂ}
    (hx : D.IsLinkColourValue ζ L C x) {value : (Fin (seifertStrands cs h) → I → ℕ) → ℂ}
    (hv : ∀ g ∈ Fintype.piFinset fun p => (C (e p)).support,
      IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
        (fun p => WeylModule D (D.quantumParameter ζ) (g p)) (seifertBraid cs h) id (value g)) :
    x = ∑ g ∈ Fintype.piFinset fun p => (C (e p)).support, (∏ p, C (e p) (g p)) *
      ((D.rMatrixRoot ζ ^ ∑ p : Fin (seifertStrands cs h),
        seifertFraming cs p * weylTwistExponent D (g p) : ℂˣ) : ℂ) * value g := by
  obtain ⟨⟨φ, hφ, hl⟩, hframe⟩ := hL
  obtain ⟨u, hu⟩ := ofWord_surjective (seifertBraid cs h)
  let p₀ : Fin L.numComponents := e ⟨0, by unfold seifertStrands; omega⟩
  let ext : ℕ → Fin L.numComponents := fun q =>
    if hq : q < seifertStrands cs h then e ⟨q, hq⟩ else p₀
  have hext : ∀ q : Fin (seifertStrands cs h), ext q = e q := fun q => dif_pos q.isLt
  have hv' : ∀ g ∈ Fintype.piFinset fun j => (C j).support,
      IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
        (fun j => WeylModule D (D.quantumParameter ζ) (g j)) (BraidGroup.ofWord u) e
          (value (g ∘ e)) := fun g hg => by
    obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD (hD.rMatrixRoot_pow ζ)
      (BraidGroup.ofWord u) e fun p => (hl.apply_eq_iff _ p).2
        (by rw [hu]; exact (Equiv.Perm.SameCycle.refl _ _).apply_left)
    have hge : (g ∘ e) ∈ Fintype.piFinset fun p => (C (e p)).support := by
      simp only [Fintype.mem_piFinset] at hg ⊢
      exact fun p => hg (e p)
    show IsColouredInvariant D _ _ _ _ e (value (g ∘ e))
    exact (IsColouredInvariant.eq_of_rename (g := g) hD e (hu.symm ▸ hv _ hge) hz).symm ▸ hz
  have key := IsLinkColourValue.eq_sum_of_labelEquiv (M := L.toLink) (φ := L.framing)
    (hφ := L.isFraming) hx (value := fun g => value (g ∘ e)) hl hext hext (hu ▸ .refl _) hv'
  rw [key]
  refine sum_nbij' (fun g => g ∘ e) (fun g => g ∘ e.symm) (fun g hg => ?_) (fun g hg => ?_)
    (fun g _ => by ext; simp) (fun g _ => by ext; simp) fun g _ => ?_
  · simp only [Fintype.mem_piFinset, Function.comp_apply] at hg ⊢
    exact fun p => hg (e p)
  · simp only [Fintype.mem_piFinset, Function.comp_apply] at hg ⊢
    intro j
    simpa using hg (e.symm j)
  · rw [BraidWord.crossingLabelSum_eq_zero_of_injective
      (fun a b hab => by simp [selfCrossingExponent, hab]) u e.injective, sub_zero,
      ← Equiv.prod_comp e, ← Equiv.sum_comp e, mul_assoc]
    simp [hframe]

theorem levelColour_apply (n k : ℕ) (w : Fin (n - 1) → ℕ) :
    levelColour n k w = if w ∈ levelWeights n k then suQuantumDimension n k w else 0 := by
  classical
  rw [levelColour, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, sum_ite_eq', suQuantumDimension]

/-- The value in the colour of the level of a model link is the sum over the weights of the level
of the dimensions, the twists to the framings and the coloured numbers of the model braid. -/
theorem IsLinkColourValue.eq_sum_levelWeights_of_isSeifertModel {n k : ℕ}
    (hD : (typeA (n - 1)).IsFiniteType) {L : SpatialFramedLink} {cs : List (List ℤ)} {h : ℕ}
    {e : Fin (seifertStrands cs h) ≃ Fin L.numComponents} (hL : L.IsSeifertModel cs h e) {x : ℂ}
    (hx : (typeA (n - 1)).IsLinkColourValue (suLevelRoot n k) L (fun _ => levelColour n k) x)
    {value : (Fin (seifertStrands cs h) → Fin (n - 1) → ℕ) → ℂ}
    (hv : ∀ g ∈ Fintype.piFinset fun _ => levelWeights n k,
      IsColouredInvariant (typeA (n - 1)) ((typeA (n - 1)).quantumParameter (suLevelRoot n k))
        ((typeA (n - 1)).rMatrixRoot (suLevelRoot n k))
        (fun p => WeylModule (typeA (n - 1))
          ((typeA (n - 1)).quantumParameter (suLevelRoot n k)) (g p))
        (seifertBraid cs h) id (value g)) :
    x = ∑ g ∈ Fintype.piFinset fun _ : Fin (seifertStrands cs h) => levelWeights n k,
      (∏ p, suQuantumDimension n k (g p) * suTwistValue n k (g p) ^ seifertFraming cs p) *
        value g := by
  classical
  have hsub : (levelColour n k).support ⊆ levelWeights n k := fun w hw => by
    rw [Finsupp.mem_support_iff, levelColour_apply] at hw
    exact (ite_ne_right_iff.1 hw).1
  rw [IsLinkColourValue.eq_sum_of_isSeifertModel hD hL hx fun g hg =>
    hv g (Fintype.piFinset_subset _ _ (fun _ => hsub) hg)]
  refine (sum_subset (Fintype.piFinset_subset _ _ fun _ => hsub) fun g hg hg' => ?_).trans
    (sum_congr rfl fun g hg => ?_)
  · simp only [Fintype.mem_piFinset, not_forall, Finsupp.notMem_support_iff] at hg'
    obtain ⟨p, hp⟩ := hg'
    rw [prod_eq_zero (mem_univ p) hp, zero_mul, zero_mul]
  · simp only [Fintype.mem_piFinset] at hg
    simp only [levelColour_apply, if_pos (hg _), prod_mul_distrib]
    congr 2
    have key : ∀ z : ℂˣ, ∀ f : Fin (seifertStrands cs h) → ℤ,
        ((z ^ ∑ p, f p : ℂˣ) : ℂ) = ∏ p, ((z ^ f p : ℂˣ) : ℂ) := fun z f => by
      rw [← Units.coe_prod]
      refine congrArg _ ?_
      induction (univ : Finset (Fin (seifertStrands cs h))) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
    rw [key]
    refine prod_congr rfl fun p _ => ?_
    rw [suTwistValue, ← Units.val_zpow_eq_zpow_val, mul_comm, zpow_mul]

end CartanDatum

end Canon

end
