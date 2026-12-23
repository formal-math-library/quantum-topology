import Canon.Other.Proofs.Lemmas.Manifold.BentBordism
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Fold
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.ForgetOrientation

/-!
# Laws of folded cylinders

A folded cylinder is determined by any local diffeomorphism out of the cylinder with the same
fibres. So conjugate involutions fold to reparametrised bordisms, a disjoint union of involutions
to the disjoint union, and the exchange of two copies of an orientable manifold to a bent
cylinder.

## Main definitions

* `ClosedManifold.FreeInvolution.sum`, `ClosedManifold.exchange`.

## Main results

* `ClosedManifold.FreeInvolution.isEquivalent_foldBordism`;
* `isEquivalent_foldBordism_conj`, `isEquivalent_foldBordism_sum`,
  `isEquivalent_foldBordism_exchange`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Canon.ClosedManifold

open Canon.Manifold

variable {d : ℕ} {X X' : ClosedManifold d}

namespace FreeInvolution

variable (ν : X.FreeInvolution)

/-- A surjective local diffeomorphism out of the cylinder with the fibres of the fold makes a
bordism equivalent to the folded cylinder. -/
theorem isEquivalent_foldBordism {W : UnorientedBordism (ClosedManifold.empty d) X}
    (g : X.carrier × Icc (0 : ℝ) 1 → W.carrier)
    (hg : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ g) (hs : Surjective g)
    (heq : ∀ a b, g a = g b ↔ b = a ∨ b = ν.turn a)
    (hout : ∀ p, g (cylinderCollarBot X.carrier p) = W.outCollar p) :
    UnorientedBordism.IsEquivalent ν.foldBordism W := by
  let Φ : ν.Space → W.carrier := Quotient.lift g fun a b h ↦ (heq a b).2 h
  have hΦ : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ Φ := fun q ↦ by
    obtain ⟨a, rfl⟩ := ν.surjective_fold q
    exact (ν.isLocalDiffeomorph_fold a).of_comp_right (h := Φ) (hg a)
  refine ⟨hΦ.diffeomorphOfBijective ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩, fun x ↦ isEmptyElim x,
    fun y ↦ Eventually.of_forall hout⟩
  · obtain ⟨a, rfl⟩ := ν.surjective_fold u
    obtain ⟨b, rfl⟩ := ν.surjective_fold v
    exact ν.fold_eq_fold_iff.2 ((heq a b).1 huv)
  · obtain ⟨a, ha⟩ := hs w
    exact ⟨ν.fold a, ha⟩

/-- Conjugate involutions fold to the same bordism, reparametrised. -/
theorem isEquivalent_foldBordism_conj (ν' : X'.FreeInvolution)
    (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X'.carrier)
    (hφ : ∀ x, φ (ν.toDiffeomorph x) = ν'.toDiffeomorph (φ x)) :
    UnorientedBordism.IsEquivalent ν.foldBordism (ν'.foldBordism.postcomp φ.symm) := by
  let ψ := φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞)
  have hψ : ∀ a, ψ (ν.turn a) = ν'.turn (ψ a) := fun a ↦ Prod.ext (hφ a.1) rfl
  refine ν.isEquivalent_foldBordism (W := ν'.foldBordism.postcomp φ.symm) (ν'.fold ∘ ψ)
    (fun a ↦ (ψ.isLocalDiffeomorph a).comp _ _ (ν'.isLocalDiffeomorph_fold _))
    (ν'.surjective_fold.comp ψ.surjective) (fun a b ↦ ?_) fun p ↦ rfl
  show ν'.fold (ψ a) = ν'.fold (ψ b) ↔ _
  rw [ν'.fold_eq_fold_iff, ← hψ]
  exact or_congr ψ.injective.eq_iff ψ.injective.eq_iff

/-- Two free involutions on a disjoint union. -/
def sum (ν' : X'.FreeInvolution) : (X.disjointUnion X').FreeInvolution where
  toDiffeomorph := ν.toDiffeomorph.sumCongr ν'.toDiffeomorph
  apply_apply := by
    rintro (x | x)
    exacts [congrArg Sum.inl (ν.apply_apply x), congrArg Sum.inr (ν'.apply_apply x)]
  apply_ne := by
    rintro (x | x) h
    exacts [ν.apply_ne x (Sum.inl_injective h), ν'.apply_ne x (Sum.inr_injective h)]

/-- A disjoint union of involutions folds to the disjoint union. -/
theorem isEquivalent_foldBordism_sum (ν' : X'.FreeInvolution)
    (e : (ClosedManifold.empty d).carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
      ((ClosedManifold.empty d).disjointUnion (ClosedManifold.empty d)).carrier) :
    UnorientedBordism.IsEquivalent (ν.sum ν').foldBordism
      ((ν.foldBordism.sum ν'.foldBordism).precomp e) := by
  refine (ν.sum ν').isEquivalent_foldBordism
    (W := (ν.foldBordism.sum ν'.foldBordism).precomp e) (sumProdMap ν.fold ν'.fold)
    (isLocalDiffeomorph_sumProdMap ν.isLocalDiffeomorph_fold ν'.isLocalDiffeomorph_fold)
    (fun w ↦ ?_) (fun a b ↦ ?_) ?_
  · rcases w with w | w
    · obtain ⟨a, rfl⟩ := ν.surjective_fold w
      exact ⟨(Sum.inl a.1, a.2), rfl⟩
    · obtain ⟨a, rfl⟩ := ν'.surjective_fold w
      exact ⟨(Sum.inr a.1, a.2), rfl⟩
  · have hl := Sum.inl_injective.prodMap (f := (Sum.inl : X.carrier → X.carrier ⊕ X'.carrier))
      (g := (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) injective_id
    have hr := Sum.inr_injective.prodMap (f := (Sum.inr : X'.carrier → X.carrier ⊕ X'.carrier))
      (g := (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) injective_id
    obtain ⟨x | x, s⟩ := a <;> obtain ⟨y | y, t⟩ := b
    · show Sum.inl (ν.fold (x, s)) = Sum.inl (ν.fold (y, t)) ↔ _
      rw [Sum.inl.injEq, ν.fold_eq_fold_iff]
      exact or_congr hl.eq_iff.symm (hl.eq_iff (b := ν.turn (x, s))).symm
    · exact ⟨fun h ↦ absurd h Sum.inl_ne_inr, fun h ↦ absurd h fun h ↦ h.elim
        (fun h ↦ Sum.inr_ne_inl (congrArg Prod.fst h))
        fun h ↦ Sum.inr_ne_inl (congrArg Prod.fst h)⟩
    · exact ⟨fun h ↦ absurd h Sum.inr_ne_inl, fun h ↦ absurd h fun h ↦ h.elim
        (fun h ↦ Sum.inl_ne_inr (congrArg Prod.fst h))
        fun h ↦ Sum.inl_ne_inr (congrArg Prod.fst h)⟩
    · show Sum.inr (ν'.fold (x, s)) = Sum.inr (ν'.fold (y, t)) ↔ _
      rw [Sum.inr.injEq, ν'.fold_eq_fold_iff]
      exact or_congr hr.eq_iff.symm (hr.eq_iff (b := ν'.turn (x, s))).symm
  · rintro ⟨x | x, t⟩ <;> rfl

end FreeInvolution

variable (X) in
/-- The exchange of two copies of a manifold. -/
def exchange : (X.disjointUnion X).FreeInvolution where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 d) X.carrier ∞ X.carrier
  apply_apply := by rintro (x | x) <;> rfl
  apply_ne := by
    rintro (x | x)
    exacts [Sum.inr_ne_inl, Sum.inl_ne_inr]

end Canon.ClosedManifold

namespace Canon

open Canon.Manifold

variable {d : ℕ}

/-- The exchange of two copies of an orientable manifold folds to the bent cylinder. -/
theorem isEquivalent_foldBordism_exchange (Z : ClosedOrientedManifold d) :
    UnorientedBordism.IsEquivalent (ClosedManifold.exchange Z.forget).foldBordism
      (Bordism.cylinder (Diffeomorph.refl _ Z.carrier ∞)
        (isOrientationPreserving_id Z.orientation)).bend.forget := by
  let g : (Z.carrier ⊕ Z.carrier) × Icc (0 : ℝ) 1 → Z.carrier × Icc (0 : ℝ) 1 :=
    fun a ↦ Sum.elim (fun z ↦ (z, a.2)) (fun z ↦ (z, intervalFlip a.2)) a.1
  have hg : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ g := fun a ↦ by
    obtain ⟨x | x, s⟩ := a
    · exact ((isLocalDiffeomorph_inl x).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph s)).of_comp_right
        ((Diffeomorph.refl (collarModel d) _ ∞).isLocalDiffeomorph (x, s))
    · exact ((isLocalDiffeomorph_inr x).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph s)).of_comp_right
        (((Diffeomorph.refl (𝓡 d) _ ∞).isLocalDiffeomorph x).prodMap
          (intervalFlip.isLocalDiffeomorph s))
  refine (ClosedManifold.exchange Z.forget).isEquivalent_foldBordism
    (W := (Bordism.cylinder _ _).bend.forget) g hg
    (fun w ↦ ⟨(Sum.inl w.1, w.2), rfl⟩) (fun a b ↦ ?_) ?_
  · have hflip := intervalFlip_intervalFlip
    obtain ⟨x | x, s⟩ := a <;> obtain ⟨y | y, t⟩ := b
    · show (x, s) = (y, t) ↔ (Sum.inl y, t) = (Sum.inl x, s) ∨ (Sum.inl y, t) = (Sum.inr x, _)
      simp [eq_comm]
    · show (x, s) = (y, intervalFlip t) ↔
        (Sum.inr y, t) = (Sum.inl x, s) ∨ (Sum.inr y, t) = (Sum.inr x, intervalFlip s)
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_or, Sum.inr.injEq]
      exact ⟨fun h ↦ ⟨h.1.symm, by rw [h.2, hflip]⟩, fun h ↦ ⟨h.1.symm, by rw [h.2, hflip]⟩⟩
    · show (x, intervalFlip s) = (y, t) ↔
        (Sum.inl y, t) = (Sum.inr x, s) ∨ (Sum.inl y, t) = (Sum.inl x, intervalFlip s)
      simp [eq_comm]
    · show (x, intervalFlip s) = (y, intervalFlip t) ↔
        (Sum.inr y, t) = (Sum.inr x, s) ∨ (Sum.inr y, t) = (Sum.inl x, _)
      simp [eq_comm]
  · rintro ⟨x | x, t⟩ <;> rfl

end Canon
