import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.CouponSum

/-!
# Sums of coupons on named ends

The sums of coupons over dual bases only see the objects of the names: when these are those of a
summand below and one above, of the strand through and of the middle, the sums are the blocks of
the induced half-braiding.

## Main results

* `Canon.FusionCode.heq_sum_strand`, `Canon.FusionCode.heq_sum_coStrand`
* `Canon.pairingDualBasis_map`: dual bases of pairings that correspond.
-/

open CategoryTheory MonoidalCategory Module Limits

noncomputable section

namespace Canon

universe w v u t

/-- Corresponding pairings have corresponding dual bases. -/
theorem pairingDualBasis_map {k : Type*} [Field k] {H H' : Type v} {H₁ H₁' : Type t}
    [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H'] [AddCommGroup H₁] [Module k H₁]
    [AddCommGroup H₁'] [Module k H₁'] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : H →ₗ[k] H' →ₗ[k] k) (hB : Function.Bijective B.flip)
    (B₁ : H₁ →ₗ[k] H₁' →ₗ[k] k) (hB₁ : Function.Bijective B₁.flip)
    (e : H ≃ₗ[k] H₁) (e' : H' ≃ₗ[k] H₁') (h : ∀ x y, B₁ (e x) (e' y) = B x y)
    (b : Basis κ k H) (i : κ) :
    pairingDualBasis B₁ hB₁ (b.map e) i = e' (pairingDualBasis B hB b i) :=
  (eq_pairingDualBasis B₁ hB₁ _ _ _ fun j => by
    rw [Basis.map_apply, h, pairing_pairingDualBasis]).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

namespace FusionCode

open TuraevViro (statePairing statePairing_flip_bijective reverseEnds)
open DrinfeldCenter (strand coStrand inductionBlock inductionBlockInv)

variable (k) in
/-- The pairing of the vectors of two words whose second is, as objects, the reverse of the
first. -/
abbrev castPairing (L : List (TangleEnd C)) {Z : C} (e : Z = endsObject id (reverseEnds L)) :
    (𝟙_ C ⟶ endsObject id L) →ₗ[k] (𝟙_ C ⟶ Z) →ₗ[k] k :=
  (statePairing id k L).compl₂ (Linear.rightComp k (𝟙_ C) (eqToHom e))

/-- This pairing is non-degenerate. -/
theorem castPairing_flip_bijective (L : List (TangleEnd C)) {Z : C}
    (e : Z = endsObject id (reverseEnds L)) : Function.Bijective (castPairing k L e).flip :=
  (statePairing_flip_bijective id k L).comp
    ⟨fun f f' h => (cancel_mono (eqToHom e)).1 h, fun f => ⟨f ≫ eqToHom e.symm, by simp⟩⟩

variable {ι : Type*} [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s)
  {O O' N N' P Q R P₂ Q₂ R₂ X' : C} {i l : ι} {B Y X : C}
  {τ : Type*} [Fintype τ] [DecidableEq τ]

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The words of the two sides at a tunnel entered from the lower left, as objects. -/
theorem endsObject_overWords (hO : O = O') (hN : N = N') (hP : P₂ = P) (hQ : Q₂ = Q)
    (hR : R₂ = R) :
    endsObject id [(P₂, true), (Q₂, true), (R₂, false), (N, true), (O, false)] =
      endsObject id (reverseEnds [(O', true), (N', false), (R, true), (Q, false), (P, false)]) := by
  subst hO hN hP hQ hR
  rfl

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The words of the two sides at a tunnel entered from the lower right, as objects. -/
theorem endsObject_underWords (hO : O = O') (hN : N = N') (hP : P = P₂) (hQ : Q = Q₂)
    (hR : R = R₂) :
    endsObject id [(R, true), (Q, false), (P, false), (N, true), (O, false)] =
      endsObject id
        (reverseEnds [(O', true), (N', false), (P₂, true), (Q₂, true), (R₂, false)]) := by
  subst hO hN hP hQ hR
  rfl

variable (hδ0 : ∀ j, qdim k (s j) ≠ 0) (hO : O = s i) (hO' : O' = s i) (hN : N = s l)
  (hN' : N' = s l) (hP : P = B) (hR : R = B) (hP₂ : P₂ = B) (hR₂ : R₂ = B) (hQ : Q = Y)
  (hQ₂ : Q₂ = Y) (hX : X' = X)

include hδ0 hO hO' hN hN' hP hR hP₂ hR₂ hQ hQ₂ hX

/-- **The sum of the strands through the coupons from the lower left**, on named ends. -/
theorem heq_sum_strand
    (e : endsObject id [(P₂, true), (Q₂, true), (R₂, false), (N, true), (O, false)] =
      endsObject id (reverseEnds [(O', true), (N', false), (R, true), (Q, false), (P, false)]))
    (b : Basis τ k
      (𝟙_ C ⟶ endsObject id [(O', true), (N', false), (R, true), (Q, false), (P, false)])) :
    HEq (∑ t, strand X' (overLeft (F := id) (o := O) (n := N) (u := P₂) (y := Q₂) (u' := R₂)
          (pairingDualBasis (castPairing k _ e) (castPairing_flip_bijective _ e) b t))
        (overRight (F := id) (o := O') (n := N') (u := P) (y := Q) (u' := R) (b t)))
      ((qdim k (s i))⁻¹ • inductionBlock h X ((B ⊗ Y) ⊗ (Bᘁ : C)) i l) := by
  subst hO hO' hN hN' hP hR hP₂ hR₂ hQ hQ₂ hX
  refine heq_of_eq (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    (sum_strand_over_eq h hδ0 R₂ Q₂ X' i l b))
  have key : ∀ (Pr : _ →ₗ[k] (𝟙_ C ⟶ endsObject id (reverseEnds _)) →ₗ[k] k)
      (hPr : Function.Bijective Pr.flip), Pr = statePairing id k _ →
      pairingDualBasis Pr hPr b = pairingDualBasis (statePairing id k _)
        (statePairing_flip_bijective id k _) b := by
    rintro _ _ rfl
    rfl
  have heq : castPairing k _ e = statePairing id k _ := LinearMap.ext fun x =>
    LinearMap.ext fun y => congrArg (statePairing id k _ x) (Category.comp_id y)
  rw [show pairingDualBasis (castPairing k _ e) (castPairing_flip_bijective _ e) b = _ from
    key _ (castPairing_flip_bijective _ e) heq]
  rfl

/-- **The sum of the strands through the coupons from the lower right**, on named ends. -/
theorem heq_sum_coStrand
    (hδ : ∀ j, rightQuantumTrace (PivotalCategory.pivotalIso (s j)).inv =
      qdim k (s j) • 𝟙 (𝟙_ C))
    (e : endsObject id [(R, true), (Q, false), (P, false), (N, true), (O, false)] =
      endsObject id
        (reverseEnds [(O', true), (N', false), (P₂, true), (Q₂, true), (R₂, false)]))
    (b : Basis τ k
      (𝟙_ C ⟶ endsObject id [(O', true), (N', false), (P₂, true), (Q₂, true), (R₂, false)])) :
    HEq (∑ t, coStrand X' (underLeft (F := id) (o := O) (n := N) (u := P) (y := Q) (u' := R)
          (pairingDualBasis (castPairing k _ e) (castPairing_flip_bijective _ e) b t))
        (underRight (F := id) (o := O') (n := N') (u := P₂) (y := Q₂) (u' := R₂) (b t)))
      ((qdim k (s i))⁻¹ • inductionBlockInv h (fun j => PivotalCategory.pivotalIso (s j))
        (fun j => qdim k (s j)) X ((B ⊗ Y) ⊗ (Bᘁ : C)) i l) := by
  subst hO hO' hN hN' hP hR hP₂ hR₂ hQ hQ₂ hX
  refine heq_of_eq (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    (sum_coStrand_under_eq h hδ0 R₂ Q₂ X' i l hδ b))
  have key : ∀ (Pr : _ →ₗ[k] (𝟙_ C ⟶ endsObject id (reverseEnds _)) →ₗ[k] k)
      (hPr : Function.Bijective Pr.flip), Pr = statePairing id k _ →
      pairingDualBasis Pr hPr b = pairingDualBasis (statePairing id k _)
        (statePairing_flip_bijective id k _) b := by
    rintro _ _ rfl
    rfl
  have heq : castPairing k _ e = statePairing id k _ := LinearMap.ext fun x =>
    LinearMap.ext fun y => congrArg (statePairing id k _ x) (Category.comp_id y)
  rw [show pairingDualBasis (castPairing k _ e) (castPairing_flip_bijective _ e) b = _ from
    key _ (castPairing_flip_bijective _ e) heq]
  rfl

end FusionCode

end Canon
