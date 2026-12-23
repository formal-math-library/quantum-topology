/-
A split unknot of the surgery link with a meridian among the loops.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.LinkInvariant
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.LinkingMatrix
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.PairSplit
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.UnknotLinking
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.MeridianPair
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Premodular

/-!
# A split unknot of the surgery link with a meridian among the loops

A circle of framing number zero on the edge of a disc off a surgery link and off its loops is
adjoined to the link, and a meridian of it, framed along it, to the loops. The link gains one in
nullity and nothing in inertia, and the number of the pair is multiplied by the sum of the squared
dimensions, each weighted by the loop of the weights round its colour.

## Main results

* `HandleCalculus.sigma_join_unknot`
* `HandleCalculus.sum_qdim_mul_ring_mul_qdim`
* `HandleCalculus.pairValue_join_meridian`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric Real
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink qdim loopScalar muegerCentre sphericalDim rimPoint
  AreDisjointLoops gaussLinkingIntegral unitPoint)
open Canon.RibbonValue (valueWithLoops valueWithLoops_eq_sum valueWithLoops_of_disjoint value
  withLoops emptyGraph disjoint_emptyGraph surgeryFactor)

namespace HandleCalculus

universe w v u

/-- A split unknot of framing number zero does not change the indices of inertia and adds one to
the nullity of a link. -/
theorem sigma_join_unknot {F C : SpatialFramedLink} (h : F.IsApart C) (hC : C.numComponents = 1)
    (hf : ∀ i, C.framingNumber i = 0) {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i, range (C.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ F.toFramedLink.image) :
    (F.join C h).sigmaPos = F.sigmaPos ∧ (F.join C h).sigmaNeg = F.sigmaNeg ∧
      oneHandleCount (F.join C h) = oneHandleCount F + 1 := by
  set g := SpatialFramedLink.joinEquiv h
  obtain ⟨hblock, hCz⟩ := linkingMatrix_join_unknot h hC hf hd himm hinj hrim hmiss
  obtain ⟨hp, hn⟩ := Canon.IntegralForm.sigPos_fromBlocks F.linkingMatrix C.linkingMatrix
  have he := Canon.IntegralForm.equivalent_realForm_reindex g.symm (F.join C h).linkingMatrix
  rw [Matrix.reindex_apply, Equiv.symm_symm, hblock] at he
  have h0 : C.sigmaPos = 0 ∧ C.sigmaNeg = 0 :=
    Nat.add_eq_zero_iff.1 (sigmaPos_add_sigmaNeg_eq_zero hCz)
  have hP : (F.join C h).sigmaPos = F.sigmaPos :=
    he.sigPos_eq.trans (hp.trans ((congrArg (_ + ·) h0.1).trans (add_zero _)))
  have hN : (F.join C h).sigmaNeg = F.sigmaNeg :=
    he.sigNeg_eq.trans (hn.trans ((congrArg (_ + ·) h0.2).trans (add_zero _)))
  refine ⟨hP, hN, ?_⟩
  have h1 := sigmaPos_add_sigmaNeg_le F
  have h2 : (F.join C h).numComponents = F.numComponents + C.numComponents := rfl
  simp only [oneHandleCount, hP, hN, h2, hC]
  omega

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

open scoped Classical in
/-- The squared dimensions, each weighted by the loop of the weights round its colour, add up to
the dimension of the category times the transparent part of the weights. -/
theorem sum_qdim_mul_ring_mul_qdim (u : SimpleClass C → k) :
    ∑ s : SimpleClass C,
        qdim k s.rep * (∑ U : SimpleClass C, u U * loopScalar k s.rep U.rep) * qdim k s.rep =
      sphericalDim k C *
        ∑ s : SimpleClass C with muegerCentre C s.rep, u s * qdim k s.rep := by
  have hsym : ∀ s U : SimpleClass C, loopScalar k s.rep U.rep * qdim k s.rep =
      loopScalar k U.rep s.rep * qdim k U.rep := fun s U => by
    rw [← Canon.hopfLinkScalar_eq_loopScalar_mul, ← Canon.hopfLinkScalar_eq_loopScalar_mul,
      Canon.hopfLinkScalar_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  calc ∑ s : SimpleClass C, qdim k s.rep * (u U * loopScalar k s.rep U.rep) * qdim k s.rep
      = u U * qdim k U.rep * ∑ s : SimpleClass C, qdim k s.rep * loopScalar k U.rep s.rep := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        linear_combination (qdim k s.rep * u U) * hsym s U
    _ = _ := by
        rw [sum_qdim_mul_loopScalar]
        split_ifs <;> ring

/-- **A circle with a meridian.** A split unknot of framing number zero adjoined to the surgery
link, with a meridian framed along it adjoined to the loops, multiplies the number of the pair by
the dimensions squared, each weighted by the loop of the weights round its colour. -/
theorem pairValue_join_meridian (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) {u : SimpleClass C → k}
    (hu : ∀ s, u (t s) = u s) {F K D L : SpatialFramedLink} (hKF : K.IsApart F)
    (hFD : F.IsApart D) (hKL : K.IsApart L) (hJ : (K.join L hKL).IsApart (F.join D hFD))
    (hD : D.numComponents = 1) (hf : ∀ i, D.framingNumber i = 0)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i, range (D.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ K.toFramedLink.image ∪ F.toFramedLink.image)
    {τ : Fin D.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : D.toLink.IsOpenTubeFamily τ)
    (hτm : ∀ i q, τ i q ∉ K.toFramedLink.image ∪ F.toFramedLink.image)
    (hL : L.numComponents = 1) {c σ e : ℝ} (hc : 0 < c) (hσ : σ = 1 ∨ σ = -1) (he : e ≠ 0)
    (i : Fin D.numComponents)
    (hmer : ∀ j s, L.curve j s = τ i (0, c • unitPoint (σ * s)))
    (hframe : ∀ j s, L.framing j s = fderiv ℝ (τ i) (0, c • unitPoint (σ * s)) (e, 0)) :
    pairValue k (F.join D hFD) (K.join L hKL) (fun _ => u) =
        (∑ s : SimpleClass C,
          qdim k s.rep * (∑ U : SimpleClass C, u U * loopScalar k s.rep U.rep) * qdim k s.rep) *
          pairValue k F K (fun _ => u) ∧
      oneHandleCount (F.join D hFD) = oneHandleCount F + 1 := by
  classical
  have : Subsingleton (Fin D.numComponents) := by rw [hD]; infer_instance
  obtain ⟨hP, hN, hcount⟩ := sigma_join_unknot hFD hD hf hd himm hinj hrim
    fun z hz hm => hmiss z hz (.inr hm)
  refine ⟨?_, hcount⟩
  rw [pairValue, pairValue, show surgeryFactor k C (F.join D hFD) = surgeryFactor k C F by
    simp only [surgeryFactor, hP, hN], ← mul_div_assoc]
  refine congrArg (· / _) ?_
  have hDL : D.IsApart L := fun a b s r e' => by
    rw [hmer, ← hτ.core a s] at e'
    exact smul_ne_zero hc.ne' (Circle.coe_ne_zero _) (hτ.eq_imp _ _ _ _ e').2.1.symm
  set A := K.join F hKF
  set B := D.join L hDL
  set J := (K.join L hKL).join (F.join D hFD) hJ
  let e₀ : Fin ((K.numComponents + L.numComponents) + (F.numComponents + D.numComponents)) ≃
      Fin (K.numComponents + F.numComponents) ⊕ Fin (D.numComponents + L.numComponents) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans
        (Equiv.sumCongr finSumFinEquiv ((Equiv.sumComm _ _).trans finSumFinEquiv))))
  have e₁ : ∀ a, e₀ (finSumFinEquiv (.inl (finSumFinEquiv (.inl a)))) =
      .inl (finSumFinEquiv (.inl a)) := fun a => by simp [e₀]
  have e₂ : ∀ a, e₀ (finSumFinEquiv (.inl (finSumFinEquiv (.inr a)))) =
      .inr (finSumFinEquiv (.inr a)) := fun a => by simp [e₀]
  have e₃ : ∀ a, e₀ (finSumFinEquiv (.inr (finSumFinEquiv (.inl a)))) =
      .inl (finSumFinEquiv (.inr a)) := fun a => by simp [e₀]
  have e₄ : ∀ a, e₀ (finSumFinEquiv (.inr (finSumFinEquiv (.inr a)))) =
      .inr (finSumFinEquiv (.inl a)) := fun a => by simp [e₀]
  have hb : ∀ i, J.toFramedLink.band i =
      Sum.elim A.toFramedLink.band B.toFramedLink.band (e₀ i) := fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    refine (band_join hJ i).trans ?_
    rcases i with i | i <;> obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i <;> rcases i with i | i
    · exact (band_join hKL _).trans ((band_join hKF (.inl i)).symm.trans
        (congrArg (Sum.elim A.toFramedLink.band B.toFramedLink.band) (e₁ i)).symm)
    · exact (band_join hKL _).trans ((band_join hDL (.inr i)).symm.trans
        (congrArg (Sum.elim A.toFramedLink.band B.toFramedLink.band) (e₂ i)).symm)
    · exact (band_join hFD _).trans ((band_join hKF (.inr i)).symm.trans
        (congrArg (Sum.elim A.toFramedLink.band B.toFramedLink.band) (e₃ i)).symm)
    · exact (band_join hFD _).trans ((band_join hDL (.inl i)).symm.trans
        (congrArg (Sum.elim A.toFramedLink.band B.toFramedLink.band) (e₄ i)).symm)
  let W₁ : Fin (K.numComponents + F.numComponents) → SimpleClass C → k :=
    fun i => Sum.elim (fun _ => u) (fun _ s => qdim k s.rep) (finSumFinEquiv.symm i)
  let W₂ : Fin (D.numComponents + L.numComponents) → SimpleClass C → k :=
    fun i => Sum.elim (fun _ s => qdim k s.rep) (fun _ => u) (finSumFinEquiv.symm i)
  have hW : (fun i => Sum.elim (fun _ => u) (fun _ s => qdim k s.rep) (finSumFinEquiv.symm i)) =
      fun i => Sum.elim W₁ W₂ (e₀ i) := funext fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i <;> obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i <;> rcases i with i | i
    · rw [e₁]; simp [W₁]
    · rw [e₂]; simp [W₂]
    · rw [e₃]; simp [W₁]
    · rw [e₄]; simp [W₂]
  let e' : Fin J.toFramedLink.numComponents ≃
      Fin A.toFramedLink.numComponents ⊕ Fin B.toFramedLink.numComponents := e₀
  refine (pairSum_eq_valueWithLoops_join hJ _).trans (((congrArg
    (valueWithLoops k (emptyGraph C) J.toFramedLink fun s : SimpleClass C => s.rep) hW).trans
      (valueWithLoops_eq_sum e' hb (disjoint_emptyGraph _) (disjoint_emptyGraph _)
        (fun s : SimpleClass C => s.rep) W₁ W₂)).trans ?_)
  rw [pairSum_eq_valueWithLoops_join hKF, valueWithLoops_of_disjoint (disjoint_emptyGraph _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  set R := withLoops (emptyGraph C) A.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ ψ)
    (disjoint_emptyGraph _)
  have himg : R.1.image = K.toFramedLink.image ∪ F.toFramedLink.image :=
    (image_withLoops_emptyGraph _ _).trans (image_join hKF)
  have hE : R.1.numEdges = 0 := rfl
  have hP0 : R.1.numCoupons = 0 := rfl
  have hR : ∀ q, τ i q ∉ R.1.image := fun q => himg ▸ hτm i q
  have hdD : Disjoint D.toFramedLink.image R.1.image := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [image_toFramedLink D] at hx
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact hR _ (Subsingleton.elim j i ▸ hτ.core j s ▸ hx')
  have hdL : Disjoint L.toFramedLink.image R.1.image := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [image_toFramedLink L] at hx
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact hR _ (hmer j s ▸ hx')
  let e₅ : Fin B.toFramedLink.numComponents ≃
      Fin D.toFramedLink.numComponents ⊕ Fin L.toFramedLink.numComponents := finSumFinEquiv.symm
  have hb₂ : ∀ i, B.toFramedLink.band i =
      Sum.elim D.toFramedLink.band L.toFramedLink.band (e₅ i) := fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    exact (band_join hDL i).trans
      (congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply i).symm)
  have : Unique (Fin D.toFramedLink.numComponents) :=
    (finCongr (show D.toFramedLink.numComponents = 1 from hD)).unique
  have hsum : valueWithLoops k R B.toFramedLink (fun s : SimpleClass C => s.rep) W₂ =
      (∑ s : SimpleClass C, qdim k s.rep * (∑ U : SimpleClass C, u U * loopScalar k s.rep U.rep) *
        qdim k s.rep) * value k R := by
    refine (valueWithLoops_eq_sum e₅ hb₂ hdD hdL (fun s : SimpleClass C => s.rep)
      (fun _ s => qdim k s.rep) (fun _ => u)).trans ?_
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun f => ?_
    change Fin D.toFramedLink.numComponents → SimpleClass C at f
    rw [Fintype.prod_unique]
    have hcol : ((fun s : SimpleClass C => s.rep) ∘ f) = fun _ => (f default).rep :=
      funext fun i => congrArg (fun j => (f j).rep) (Unique.eq_default i)
    have key := valueWithLoops_meridian_tube t ht hτ i R hE hP0 hR D hD
      (fun j s => congrArg (fun a => D.curve a s) (Subsingleton.elim j i)) hdD (f default) u hu L hL
      hc hσ he hmer hframe
    rw [value_withLoops_split R A.toLink (by rw [himg, ← image_toFramedLink A, image_join])
      D hD hf hd himm hinj hrim
      (fun z hz => by rw [← image_toFramedLink A, image_join]; exact hmiss z hz) _ hdD] at key
    refine (congrArg (fun g => _ * valueWithLoops k (withLoops R D.toFramedLink g hdD)
      L.toFramedLink (fun s : SimpleClass C => s.rep) fun _ => u) hcol).trans
        ((congrArg (_ * ·) key).trans ?_)
    show qdim k (f default).rep * _ = _
    simp only [Equiv.funUnique_apply]
    ring
  exact (congrArg (_ * ·) hsum).trans (mul_left_comm _ _ _)

end HandleCalculus

end
