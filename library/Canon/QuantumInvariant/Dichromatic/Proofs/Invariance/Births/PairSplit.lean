/-
A split unknot among the loops beside a surgery link.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.SplitUnknot
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Pair.LabelledValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair

/-!
# A split unknot among the loops

A loop of framing number zero that bounds a disc off the other loops and off the surgery link
multiplies the number of the pair by the weighted sum of the dimensions.

## Main results

* `HandleCalculus.pairSum_join_split`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink qdim)
open Canon.RibbonValue (valueWithLoops valueWithLoops_eq_sum valueWithLoops_of_disjoint withLoops
  emptyGraph disjoint_emptyGraph image_withLoops)

namespace HandleCalculus

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]

/-- The number of loops beside a link in the Kirby colour is the value of the two taken
together. -/
theorem pairSum_eq_valueWithLoops_join {F K : SpatialFramedLink} (h : K.IsApart F)
    (W : Fin K.numComponents → SimpleClass C → k) :
    pairSum k F K W = valueWithLoops k (emptyGraph C) (K.join F h).toFramedLink
      (fun s : SimpleClass C => s.rep)
      (fun i => Sum.elim W (fun _ s => qdim k s.rep) (finSumFinEquiv.symm i)) := by
  let e : Fin (K.join F h).toFramedLink.numComponents ≃
      Fin K.toFramedLink.numComponents ⊕ Fin F.toFramedLink.numComponents := finSumFinEquiv.symm
  exact (valueWithLoops_eq_sum e (fun i => by
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      exact (band_join h i).trans
        (congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply i).symm))
    (disjoint_emptyGraph _) (disjoint_emptyGraph _)
    (fun s : SimpleClass C => s.rep) W fun _ s => qdim k s.rep).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **A split loop.** A loop of framing number zero that bounds a disc off the other loops and the
surgery link multiplies the number of the pair by the weighted sum of dimensions. -/
theorem pairSum_join_split {F K L : SpatialFramedLink} (hK : K.IsApart F) (hKL : K.IsApart L)
    (hJ : (K.join L hKL).IsApart F) (hL : L.numComponents = 1)
    (hf : ∀ i, L.framingNumber i = 0) {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i, range (L.curve i) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ K.toFramedLink.image ∪ F.toFramedLink.image)
    (u : SimpleClass C → k) :
    pairSum k F (K.join L hKL) (fun _ => u) =
      (∑ U : SimpleClass C, u U * qdim k U.rep) * pairSum k F K (fun _ => u) := by
  classical
  set J := (K.join L hKL).join F hJ
  set A := K.join F hK
  -- the components, the loop last
  let e : Fin ((K.numComponents + L.numComponents) + F.numComponents) ≃
      Fin (K.numComponents + F.numComponents) ⊕ Fin L.numComponents :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))))
  have heK : ∀ a, e (finSumFinEquiv (.inl (finSumFinEquiv (.inl a)))) =
      .inl (finSumFinEquiv (.inl a)) := fun a => by simp [e]
  have heL : ∀ a, e (finSumFinEquiv (.inl (finSumFinEquiv (.inr a)))) = .inr a :=
    fun a => by simp [e]
  have heF : ∀ a, e (finSumFinEquiv (.inr a)) = .inl (finSumFinEquiv (.inr a)) :=
    fun a => by simp [e]
  have hb : ∀ i, J.toFramedLink.band i =
      Sum.elim A.toFramedLink.band L.toFramedLink.band (e i) := fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    refine (band_join hJ i).trans ?_
    rcases i with i | i
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      refine (band_join hKL i).trans ?_
      rcases i with i | i
      · exact (band_join hK (.inl i)).symm.trans (congrArg (Sum.elim A.toFramedLink.band
          L.toFramedLink.band) (heK i)).symm
      · exact (congrArg (Sum.elim A.toFramedLink.band L.toFramedLink.band) (heL i)).symm
    · exact (band_join hK (.inr i)).symm.trans (congrArg (Sum.elim A.toFramedLink.band
        L.toFramedLink.band) (heF i)).symm
  let W₁ : Fin (K.numComponents + F.numComponents) → SimpleClass C → k :=
    fun i => Sum.elim (fun _ => u) (fun _ s => qdim k s.rep) (finSumFinEquiv.symm i)
  have hW : (fun i => Sum.elim (fun _ => u) (fun _ s => qdim k s.rep) (finSumFinEquiv.symm i)) =
      fun i => Sum.elim W₁ (fun _ => u) (e i) := funext fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · rw [heK]; simp [W₁]
      · rw [heL]; simp [W₁]
    · rw [heF]; simp [W₁]
  let e' : Fin J.toFramedLink.numComponents ≃
      Fin A.toFramedLink.numComponents ⊕ Fin L.toFramedLink.numComponents := e
  refine (pairSum_eq_valueWithLoops_join hJ _).trans (((congrArg
    (valueWithLoops k (emptyGraph C) J.toFramedLink fun s : SimpleClass C => s.rep) hW).trans
      (valueWithLoops_eq_sum e' hb (disjoint_emptyGraph _) (disjoint_emptyGraph _)
        (fun s : SimpleClass C => s.rep) W₁ fun _ => u)).trans ?_)
  rw [pairSum_eq_valueWithLoops_join hK, valueWithLoops_of_disjoint (disjoint_emptyGraph _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have himg : (withLoops (emptyGraph C) A.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ c)
      (disjoint_emptyGraph _)).1.image = A.toFramedLink.image := image_withLoops_emptyGraph _ _
  have hdisj : Disjoint L.toFramedLink.image (withLoops (emptyGraph C) A.toFramedLink
      ((fun s : SimpleClass C => s.rep) ∘ c) (disjoint_emptyGraph _)).1.image := by
    rw [himg, image_join]
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [image_toFramedLink L] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hrim i] at hi
    obtain ⟨z, hz, rfl⟩ := hi
    exact hmiss z (mem_sphere_zero_iff_norm.1 hz).le hx'
  refine (congrArg (_ * ·) (valueWithLoops_split_weight _ A.toLink ?_ L hL hf hd himm hinj hrim
    (fun z hz => ?_) u hdisj)).trans (mul_left_comm _ _ _)
  · rw [himg, image_toFramedLink A]
  · rw [← image_toFramedLink A, image_join]
    exact hmiss z hz

end HandleCalculus

end
