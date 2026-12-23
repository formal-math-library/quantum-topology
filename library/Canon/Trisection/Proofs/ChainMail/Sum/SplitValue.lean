/-
A split unknot of the surgery link and the number of a pair.
-/
import Canon.Other.Proofs.Lemmas.Knot.CirclePushOff
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Value
import Canon.Trisection.Proofs.ChainMail.Sum.SphereModel

/-!
# A split unknot of the surgery link

A circle of framing number zero on the edge of a disc off a surgery link and off its weighted
loops, adjoined to the surgery link, multiplies the number of the pair by the dimension of the
category.  A small horizontal circle is one.

## Main results

* `HandleCalculus.pairValue_join_unknot`
* `HandleCalculus.exists_flatDisc_moved`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink qdim sphericalDim)
open Canon.RibbonValue (valueWithLoops valueWithLoops_eq_sum valueWithLoops_of_disjoint withLoops
  emptyGraph disjoint_emptyGraph surgeryFactor image_withLoops)

namespace HandleCalculus

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The flat unit circle, shrunk and moved, bounds the flat disc about its centre. -/
theorem exists_flatDisc_moved {r : ℝ} (hr : 0 < r) (c : E3) :
    ∃ d : ℂ → E3, ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧
      InjOn d (closedBall 0 1) ∧
      (∀ i, range ((Canon.CircleFraming.flatUnknot.moved hr.ne' c).curve i) = d '' sphere 0 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖d z - c‖ ≤ r := by
  let L : ℂ →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun z => r • !₂[z.re, z.im, 0]
      map_add' := fun a b => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun a z => by ext j; fin_cases j <;> simp [mul_left_comm] }
  have hL : ∀ z, L z = r • !₂[z.re, z.im, 0] := fun z => rfl
  have hLi : Injective L := fun a b e => by
    have h := smul_right_injective E3 hr.ne' ((hL a).symm.trans (e.trans (hL b)))
    exact Complex.ext (by simpa using congrArg (fun x : E3 => x 0) h)
      (by simpa using congrArg (fun x : E3 => x 1) h)
  refine ⟨fun z => c + L z, contDiff_const.add L.contDiff, fun z _ => ?_,
    fun a _ b _ e => hLi (add_left_cancel e), fun i => ?_, fun z hz => ?_⟩
  · rw [fderiv_const_add, L.fderiv]
    exact hLi
  · rw [← Canon.range_rimPoint, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show c + r • (Canon.Link.unlink 1).curve i t = c + L (Canon.rimPoint t)
    refine (congrArg (fun x : E3 => c + r • x)
      (congrFun (Canon.CircleFraming.curve_unlink_one i) t)).trans ?_
    rw [hL, Canon.rimPoint_eq]
    congr 2
    ext j
    fin_cases j <;> simp [Canon.HopfPair.horizontalCircle, Complex.exp_mul_I,
      -Complex.ofReal_ofNat, -Complex.ofReal_mul, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  · rw [add_sub_cancel_left, hL, norm_smul, Real.norm_of_nonneg hr.le]
    refine mul_le_of_le_one_right hr.le ?_
    rw [show ‖(!₂[z.re, z.im, 0] : E3)‖ = ‖z‖ by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]]
    exact hz

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- **A split unknot.**  A circle of framing number zero on the edge of a disc off a surgery link
and its loops, adjoined to the link, multiplies the number of the pair by the dimension. -/
theorem pairValue_join_unknot {F K U : SpatialFramedLink} (hK : K.IsApart F) (hFU : F.IsApart U)
    (hJ : K.IsApart (F.join U hFU)) (hU : U.numComponents = 1) (hf : ∀ i, U.framingNumber i = 0)
    {d : ℂ → E3} (hd : ContDiff ℝ ∞ d) (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z))
    (hinj : InjOn d (closedBall 0 1)) (hrim : ∀ i, range (U.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ K.toFramedLink.image ∪ F.toFramedLink.image)
    (W : Fin K.numComponents → SimpleClass C → k) :
    pairValue k (F.join U hFU) K W = sphericalDim k C * pairValue k F K W := by
  classical
  obtain ⟨hP, hN, -⟩ :=
    sigma_join_unknot hFU hU hf hd himm hinj hrim fun z hz hm => hmiss z hz (.inr hm)
  rw [pairValue, pairValue, show surgeryFactor k C (F.join U hFU) = surgeryFactor k C F by
    simp only [surgeryFactor, hP, hN], ← mul_div_assoc]
  refine congrArg (· / _) ?_
  set J := K.join (F.join U hFU) hJ
  set A := K.join F hK
  let e : Fin (K.numComponents + (F.numComponents + U.numComponents)) ≃
      Fin (K.numComponents + F.numComponents) ⊕ Fin U.numComponents :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))
  have heK : ∀ a, e (finSumFinEquiv (.inl a)) = .inl (finSumFinEquiv (.inl a)) :=
    fun a => by simp [e]
  have heF : ∀ a, e (finSumFinEquiv (.inr (finSumFinEquiv (.inl a)))) =
      .inl (finSumFinEquiv (.inr a)) := fun a => by simp [e]
  have heU : ∀ a, e (finSumFinEquiv (.inr (finSumFinEquiv (.inr a)))) = .inr a :=
    fun a => by simp [e]
  have hb : ∀ i, J.toFramedLink.band i =
      Sum.elim A.toFramedLink.band U.toFramedLink.band (e i) := fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    refine (band_join hJ i).trans ?_
    rcases i with i | i
    · exact (band_join hK (.inl i)).symm.trans (congrArg (Sum.elim A.toFramedLink.band
        U.toFramedLink.band) (heK i)).symm
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      refine (band_join hFU i).trans ?_
      rcases i with i | i
      · exact (band_join hK (.inr i)).symm.trans (congrArg (Sum.elim A.toFramedLink.band
          U.toFramedLink.band) (heF i)).symm
      · exact (congrArg (Sum.elim A.toFramedLink.band U.toFramedLink.band) (heU i)).symm
  let W₁ : Fin (K.numComponents + F.numComponents) → SimpleClass C → k :=
    fun i => Sum.elim W (fun _ s => qdim k s.rep) (finSumFinEquiv.symm i)
  have hW : (fun i => Sum.elim W (fun _ s => qdim k s.rep) (finSumFinEquiv.symm i)) =
      fun i => Sum.elim W₁ (fun _ s => qdim k s.rep) (e i) := funext fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    · rw [heK]; simp [W₁]
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · rw [heF]; simp [W₁]
      · rw [heU]; simp
  let e' : Fin J.toFramedLink.numComponents ≃
      Fin A.toFramedLink.numComponents ⊕ Fin U.toFramedLink.numComponents := e
  refine (pairSum_eq_valueWithLoops_join hJ _).trans (((congrArg
    (valueWithLoops k (emptyGraph C) J.toFramedLink fun s : SimpleClass C => s.rep) hW).trans
      (valueWithLoops_eq_sum e' hb (disjoint_emptyGraph _) (disjoint_emptyGraph _)
        (fun s : SimpleClass C => s.rep) W₁ fun _ s => qdim k s.rep)).trans ?_)
  rw [pairSum_eq_valueWithLoops_join hK, valueWithLoops_of_disjoint (disjoint_emptyGraph _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hdisj : Disjoint U.toFramedLink.image (withLoops (emptyGraph C) A.toFramedLink
      ((fun s : SimpleClass C => s.rep) ∘ c) (disjoint_emptyGraph _)).1.image := by
    rw [image_withLoops_emptyGraph, image_join]
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [image_toFramedLink U] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hrim i] at hi
    obtain ⟨z, hz, rfl⟩ := hi
    exact hmiss z (mem_sphere_zero_iff_norm.1 hz).le hx'
  refine (congrArg (_ * ·) (valueWithLoops_split_weight _ A.toLink ?_ U hU hf hd himm hinj hrim
    (fun z hz => ?_) (fun s => qdim k s.rep) hdisj)).trans ?_
  · rw [image_withLoops_emptyGraph, image_toFramedLink A]
  · rw [← image_toFramedLink A, image_join]
    exact hmiss z hz
  · rw [← mul_assoc, show sphericalDim k C = ∑ s : SimpleClass C, qdim k s.rep ^ 2 by
      rw [Canon.sphericalDim]; convert rfl]
    simp only [W₁, A, sq]
    exact (congrArg (· * _) (mul_comm _ _)).trans (mul_assoc _ _ _)

end HandleCalculus

end
