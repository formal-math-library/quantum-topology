/-
The value of a three-manifold with weighted loops does not depend on the surgery link.
-/
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lyubashenko.Proofs.Bichrome.Presentations
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkMapAt
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Pair.LabelledValue
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Invariance of the pair value

Two surgery links glued onto one oriented three-manifold, with weighted framed loops read alike,
have one value `pairValue` in a pre-modular category whose Gauss sums are not zero, and linking
matrices of one nullity. The first is the theorem of the laws `Canon.RibbonValue.RedLaws` applied
to the labelled value, every loop carrying a label of its own and the surgery link the red one.

## Main results

* `HandleCalculus.nullity_eq_of_isPairPresentation`
* `HandleCalculus.pairValue_eq_of_isPairPresentation`
* `HandleCalculus.HasPairValue.eq`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open Canon Canon.RibbonValue Canon.Skein.RibbonLevel
open Canon.EmbeddedRibbonGraph (IsCarriedBy)

namespace HandleCalculus

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The normalisation by a root of the product of the Gauss sums is the division by their powers,
over a power of the root that counts the nullity. -/
theorem rootNormalisation_eq_div {k : Type w} [Field k] {D p q : k} (hD : D * D = p * q)
    (hp : p ≠ 0) (hq : q ≠ 0) (a b m : ℕ) (x : k) :
    (D ^ (a + b + m + 1))⁻¹ * (q / D) ^ ((a : ℤ) - b) * x =
      x / (p ^ a * q ^ b) / D ^ (m + 1) := by
  have hD0 : D ≠ 0 := fun h => mul_ne_zero hp hq (by rw [← hD, h, mul_zero])
  obtain rfl : p = D * D / q := by rw [hD, mul_div_cancel_right₀ _ hq]
  rw [zpow_sub₀ (div_ne_zero hq hD0), zpow_natCast, zpow_natCast]
  simp only [div_pow, mul_pow, pow_add, pow_one]
  field_simp

variable {Y : ClosedOrientedManifold 3} {m : ℕ} {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
  {F K F' K' : SpatialFramedLink} {e : Fin m ≃ Fin K.numComponents}
  {e' : Fin m ≃ Fin K'.numComponents}

/-- Surgery links glued onto one manifold have linking matrices of one nullity. -/
theorem nullity_eq_of_isPairPresentation (h : IsPairPresentation Y T F K e)
    (h' : IsPairPresentation Y T F' K' e') :
    ∃ n : ℕ, F.numComponents = F.sigmaPos + F.sigmaNeg + n ∧
      F'.numComponents = F'.sigmaPos + F'.sigmaNeg + n := by
  classical
  obtain ⟨-, τ, ψ, σ, hτ, g, -⟩ := h
  obtain ⟨-, τ', ψ', σ', hτ', g', -⟩ := h'
  obtain ⟨ψ₁, σ₁, g₁, hcores, -⟩ := exists_position g g' (isCompact_empty (X := E3))
    (Set.empty_disjoint _)
  obtain ⟨L, eL, τL, χ, σL, δ, δ₂, -, -, hτL, -, -, hinl, hnum, -, -, -, -, hdet, s, hs⟩ :=
    SpatialFramedLink.exists_dualPresentation hτ g₁ hτ' g' hcores
  have hcurve : ∀ i, L.curve (eL (.inl i)) = F'.curve i := fun i => funext fun t => by
    rw [← hτL.1.core, hinl, Canon.squeeze_zero, hτ'.1.core]
  have h₂ : ∀ i j, L.linkingMatrix (eL (.inl i)) (eL (.inl j)) = F'.linkingMatrix i j :=
    fun i j => by
      rcases eq_or_ne i j with rfl | hij
      · simp [SpatialFramedLink.linkingMatrix, hnum]
      · simp [SpatialFramedLink.linkingMatrix, hij, Link.linkingNumber, Canon.linkingNumber,
          hcurve i, hcurve j]
  obtain ⟨n, hF', hF, -, -⟩ :=
    IntegralForm.sigPos_sigNeg_eq_add_of_dual L.isSymm_linkingMatrix hdet eL h₂ s hs
  rw [Fintype.card_fin] at hF hF'
  exact ⟨n, hF.symm, hF'.symm⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- The labels: loop `i` has the number `i + 1`, the red label is `0`. -/
private abbrev Label : Type := DiscreteGroupCat (Multiplicative ℤ)

/-- The label of loop `i`. -/
private def loopLabel (i : Fin m) : Label := ⟨Multiplicative.ofAdd ((i : ℤ) + 1)⟩

private theorem loopLabel_injective : Function.Injective (loopLabel (m := m)) := fun i j h => by
  simpa [loopLabel, Fin.ext_iff] using congrArg DiscreteGroupCat.val h

private theorem loopLabel_ne_red (i : Fin m) : loopLabel i ≠ ⟨Multiplicative.ofAdd 0⟩ := fun h => by
  have h' : ((i : ℤ) + 1) = 0 := Multiplicative.ofAdd.injective (congrArg DiscreteGroupCat.val h)
  omega

omit [IsAlgClosed k] in
/-- The labelled value of the loops with the surgery link in red is the number of the pair. -/
private theorem labelledValue_redLoops (W : Fin m → SimpleClass C → k)
    (f : Fin K.numComponents → Label) (ρ : Label) (W' : Label → SimpleClass C → k)
    (hρ : ∀ s, W' ρ s = qdim k s.rep) (hf : ∀ i, W' (f i) = W (e.symm i))
    (hd : Disjoint F.toFramedLink.image
      (withLoops (emptyGraph Label) K.toFramedLink f (disjoint_emptyGraph _)).1.image) :
    labelledValue k W' (redLoops ρ
        (withLoops (emptyGraph Label) K.toFramedLink f (disjoint_emptyGraph _)) F hd) =
      pairSum k F K fun i => W (e.symm i) := by
  classical
  rw [redLoops, labelledValue_withLoops, pairSum]
  let E : Fin (K.numComponents + 0) ≃ Fin K.numComponents := finCongr (Nat.add_zero _)
  refine Fintype.sum_equiv (E.arrowCongr (Equiv.refl (SimpleClass C))) _ _ fun g => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_equiv E _ _ fun i => ?_) ?_
  · change Fin (K.numComponents + 0) at i
    show W' (Fin.append f _ i) (g i) = W (e.symm i) (g i)
    rw [← hf i]
    exact congrArg (fun a => W' a (g i)) (Fin.append_left f _ i)
  · simp only [funext hρ]
    let U := loopsOf (withLoops (emptyGraph Label) K.toFramedLink f (disjoint_emptyGraph _))
    let gK : Fin K.toFramedLink.numComponents → C := fun i => (g (E.symm i)).rep
    have d₁ : Disjoint F.toFramedLink.image U.image := hd.mono_right (image_loopsOf_subset _)
    have d₂ : Disjoint F.toFramedLink.image K.toFramedLink.image :=
      hd.mono_right (subset_trans subset_union_left (image_withLoops _ _ _ _).ge)
    have hU : ((K.toFramedLink.toRibbonGraph (Coupon := CouponColour C) gK).1).HasPieces
        (U.toRibbonGraph fun i => (g i).rep).1 (U.toRibbonGraph fun i => (g i).rep).1.loop
        (U.toRibbonGraph fun i => (g i).rep).1.edge
        (U.toRibbonGraph fun i => (g i).rep).1.coupon :=
      ⟨E, Equiv.refl _, Equiv.refl _,
        fun i => congrArg (fun x => (g x).rep) (E.symm_apply_apply i), fun i => i.elim0,
        fun i => i.elim0, fun i t =>
          (congrFun (Fin.append_left K.toFramedLink.band (emptyGraph Label).1.loop i) t).symm,
        fun i => i.elim0, fun i => i.elim0⟩
    let gU : Fin U.numComponents → C := fun i => (g i).rep
    have e₁ : (emptyGraph C).1.HasPieces (emptyGraph C).1 _ _ _ :=
      EmbeddedRibbonGraph.hasPieces_self _
    have h₀ : (withLoops (emptyGraph C) K.toFramedLink gK (disjoint_emptyGraph _)).1.HasPieces
        (withLoops (emptyGraph C) U gU (disjoint_emptyGraph _)).1
        (withLoops (emptyGraph C) U gU (disjoint_emptyGraph _)).1.loop
        (withLoops (emptyGraph C) U gU (disjoint_emptyGraph _)).1.edge
        (withLoops (emptyGraph C) U gU (disjoint_emptyGraph _)).1.coupon :=
      hU.union e₁ (by rw [FramedLink.image_toRibbonGraph]; exact disjoint_emptyGraph _)
        (by rw [FramedLink.image_toRibbonGraph]; exact disjoint_emptyGraph _)
    have i₁ := image_withLoops_emptyGraph U gU
    have i₂ := image_withLoops_emptyGraph K.toFramedLink gK
    refine valueWithLoops_congr (G := withLoops (emptyGraph C) U gU (disjoint_emptyGraph _))
      (G' := withLoops (emptyGraph C) K.toFramedLink gK (disjoint_emptyGraph _))
      (i₁.symm ▸ d₁) (i₂.symm ▸ d₂) (fun c => ?_) _ _
    refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
    exact (EmbeddedRibbonGraph.hasPieces_self
      (F.toFramedLink.toRibbonGraph (Coupon := CouponColour C) c).1).union h₀
      (by rw [FramedLink.image_toRibbonGraph, i₂]; exact d₂)
      (by rw [FramedLink.image_toRibbonGraph, i₁]; exact d₁)

/-- **Pair invariance.** Two surgery links glued onto one manifold, the weighted loops read alike,
have one pair value, if the Gauss sums are not zero. -/
theorem pairValue_eq_of_isPairPresentation [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    (hp : gaussSum k C ≠ 0) (hq : gaussSumInv k C ≠ 0)
    (h : IsPairPresentation Y T F K e) (h' : IsPairPresentation Y T F' K' e')
    (W : Fin m → SimpleClass C → k) :
    pairValue k F K (fun i => W (e.symm i)) = pairValue k F' K' (fun i => W (e'.symm i)) := by
  classical
  obtain ⟨n, hn, hn'⟩ := nullity_eq_of_isPairPresentation h h'
  obtain ⟨hK, τ, ψ, σ, hτ, g, hT⟩ := h
  obtain ⟨hK', τ', ψ', σ', hτ', g', hT'⟩ := h'
  let ρ : Label := ⟨Multiplicative.ofAdd 0⟩
  let W' : Label → SimpleClass C → k := Function.extend loopLabel W fun _ s => qdim k s.rep
  have hρ : ∀ s, W' ρ s = qdim k s.rep := fun s => congrFun
    (Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => loopLabel_ne_red i hi) s
  have hW : ∀ i, W' (loopLabel i) = W i := fun i => loopLabel_injective.extend_apply _ _ i
  -- the loops of the manifold as a graph
  have hoff : ∀ i t, (K.toFramedLink.band i t).proj ∉ F.toLink.image := fun i t hm =>
    disjoint_left.1 hK (K.toFramedLink.proj_band_mem_image i t)
      ((image_toFramedLink F).symm ▸ hm)
  have hb : IsFramedLinkBand T := by
    have h₁ := K.toFramedLink.isFramedLinkBand.map_at_injOn (f := ψ ∘ toSphereThree)
      (fun i j s t hst => toSphereThree_injective (g.exterior_injective
        (fun hm => hoff i s (toSphereThree_injective.mem_set_image.1 hm))
        (fun hm => hoff j t (toSphereThree_injective.mem_set_image.1 hm)) hst))
      fun i t => g.isLocalDiffeomorphAt_comp_toSphereThree (hoff i t)
    have e₁ : T = fun i t => tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (K.toFramedLink.band (e i) t) := funext fun i => funext fun t => (hT i t).symm
    rw [e₁]
    exact ⟨fun i => h₁.smooth (e i), fun i => h₁.periodic (e i),
      fun i j s t hst => ⟨e.injective (h₁.injective _ _ s t hst).1,
        (h₁.injective _ _ s t hst).2⟩, fun i t => h₁.independent (e i) t⟩
  let LT : FramedLink (𝓡 3) Y.carrier := ⟨m, T, hb⟩
  let X := (LT.toRibbonGraph (Coupon := CouponColour Label) loopLabel).1
  let G : ClosedGraph Label :=
    withLoops (emptyGraph Label) K.toFramedLink (loopLabel ∘ e.symm) (disjoint_emptyGraph _)
  let G' : ClosedGraph Label :=
    withLoops (emptyGraph Label) K'.toFramedLink (loopLabel ∘ e'.symm) (disjoint_emptyGraph _)
  have hcar : ∀ (L : SpatialFramedLink) (f : Fin m ≃ Fin L.numComponents) (φ : E3 → Y.carrier),
      (∀ i t, tangentMap (𝓡 3) (𝓡 3) φ (L.toFramedLink.band (f i) t) = T i t) →
      IsCarriedBy φ (withLoops (emptyGraph Label) L.toFramedLink (loopLabel ∘ f.symm)
        (disjoint_emptyGraph _)).1 X := fun L f φ hf => by
    refine .of_tangentMap_eq ((finCongr (Nat.add_zero _)).trans f.symm) (Equiv.refl _)
      (Equiv.refl _) (fun i => ?_) (fun i => i.elim0) (fun i => i.elim0) (fun i t => ?_)
      (fun i => i.elim0) fun i => i.elim0
    · exact (Fin.append_left (loopLabel ∘ f.symm) (emptyGraph Label).1.loopColour i).symm
    · refine (congrArg (tangentMap (𝓡 3) (𝓡 3) φ)
        (congrFun (Fin.append_left L.toFramedLink.band (emptyGraph Label).1.loop i) t)).trans ?_
      exact (congrArg (fun j => tangentMap (𝓡 3) (𝓡 3) φ (L.toFramedLink.band j t))
        (f.apply_symm_apply i).symm).trans (hf (f.symm i) t)
  have him : ∀ (L : SpatialFramedLink) (c : Fin L.toFramedLink.numComponents → Label),
      (withLoops (emptyGraph Label) L.toFramedLink c (disjoint_emptyGraph _)).1.image =
        L.toFramedLink.image := fun L c => by
    refine (image_withLoops _ _ _ _).trans (union_eq_self_of_subset_right fun x hx => ?_)
    rcases hx with hx | hx <;> obtain ⟨a, -⟩ := mem_iUnion.1 hx
    · rcases a with a | a <;> exact a.elim0
    · exact a.elim0
  have hd : Disjoint F.toFramedLink.image G.1.image := (him K _).symm ▸ hK.symm
  have hd' : Disjoint F'.toFramedLink.image G'.1.image := (him K' _).symm ▸ hK'.symm
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_eq_mul_self (gaussSum k C * gaussSumInv k C)
  have key := (redLaws_labelledValue W' ρ hρ hp hq).normalised_eq_of_gluings hτ g hτ' g'
    (G := G) (G' := G') (X := X) ⟨rfl, rfl⟩ hd hd' (hcar K e _ hT) (hcar K' e' _ hT') hD.symm
  have s₁ : labelledValue k W' (redLoops ρ G F hd) = pairSum k F K fun i => W (e.symm i) :=
    labelledValue_redLoops W (loopLabel ∘ e.symm) ρ W' hρ (fun i => hW _) hd
  have s₂ : labelledValue k W' (redLoops ρ G' F' hd') = pairSum k F' K' fun i => W (e'.symm i) :=
    labelledValue_redLoops W (loopLabel ∘ e'.symm) ρ W' hρ (fun i => hW _) hd'
  rw [s₁, s₂, hn, hn',
    rootNormalisation_eq_div hD.symm hp hq, rootNormalisation_eq_div hD.symm hp hq] at key
  refine (div_left_inj' (pow_ne_zero (n + 1) fun h0 => ?_)).1 key
  exact mul_ne_zero hp hq (by rw [hD, h0, mul_zero])

/-- **The value of a manifold with weighted loops is unique.** -/
theorem HasPairValue.eq [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    (hp : gaussSum k C ≠ 0) (hq : gaussSumInv k C ≠ 0) {W : Fin m → SimpleClass C → k}
    {z z' : k} (h : HasPairValue Y T W z) (h' : HasPairValue Y T W z') : z = z' := by
  obtain ⟨F, K, e, hP, rfl⟩ := h
  obtain ⟨F', K', e', hP', rfl⟩ := h'
  exact pairValue_eq_of_isPairPresentation hp hq hP hP' W

end HandleCalculus

end
