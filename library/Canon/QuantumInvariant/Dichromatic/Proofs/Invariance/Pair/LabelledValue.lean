/-
Values of graphs of labelled loops.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Motion
import Canon.Bridge.Proofs.SpinModular.Pair.LoopReversal
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Pair.BlowDown

/-!
# Values of graphs of labelled loops

Let `W` give to every object of an auxiliary category of labels a weight on the simple classes of
a pre-modular category. A graph with labelled loops gets the value of its loops in the weighted
colours of their labels. This value obeys the laws `Canon.RibbonValue.RedLaws` of the surgery
formula, the red label being one that carries the dimensions, on the graphs without ribbons that
end on coupons.

## Main definitions

* `HandleCalculus.labelledValue`: the value of the loops of a graph in the colours of their labels.

## Main results

* `HandleCalculus.labelledValue_congr`
* `HandleCalculus.labelledValue_withLoops`
* `HandleCalculus.redLaws_labelledValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open Canon Canon.RibbonValue Canon.Skein.RibbonLevel

namespace HandleCalculus

universe w v u v₁ u₁

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [RightRigidCategory A]

variable (k) in
/-- The value of the loops of a graph in the weighted colours of their labels. -/
def labelledValue (W : A → SimpleClass C → k) (G : ClosedGraph A) : k :=
  valueWithLoops k (emptyGraph C) (loopsOf G) (fun s : SimpleClass C => s.rep)
    fun i => W (G.1.loopColour i)

/-- Loops that move through one step of isotopy keep their value in every colour. -/
theorem labelledValue_eq_of_isotopyStep (W : A → SimpleClass C → k) {G G' : ClosedGraph A}
    (h : ClosedEmbeddedRibbonGraph.IsotopyStep G G') :
    labelledValue k W G = labelledValue k W G' := by
  classical
  obtain ⟨loop, _, _, hs, -, -, hfam, h0, -, -, eL, -, -, hcol, -, -, h1, -, -⟩ := h
  have hband : ∀ s, IsFramedLinkBand fun i t => loop i (s, t) := fun s => by
    obtain ⟨S, eS, _, _, -, -, -, hS, -, -⟩ := hfam s
    have hb₀ := S.1.isFramedLinkBand
    have hb : IsFramedLinkBand fun i => S.1.loop (eS i) :=
      ⟨fun _ => hb₀.smooth _, fun _ => hb₀.periodic _,
        fun _ _ s t h => ⟨eS.injective (hb₀.injective _ _ s t h).1, (hb₀.injective _ _ s t h).2⟩,
        fun _ t => hb₀.independent _ t⟩
    rwa [show (fun i t => loop i (s, t)) = S.1.loop ∘ eS from
      funext fun i => funext fun t => (hS i t).symm]
  rw [labelledValue, labelledValue, valueWithLoops_of_disjoint (disjoint_emptyGraph _),
    valueWithLoops_of_disjoint (disjoint_emptyGraph _)]
  refine Fintype.sum_equiv (eL.arrowCongr (Equiv.refl (SimpleClass C))) _ _ fun f => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_equiv eL _ _ fun i => ?_) ?_
  · simp [hcol]
  refine value_eq_of_isIsotopic (withLoops_isIsotopic_of_family (L := loopsOf G)
    (L' := loopsOf G') (emptyGraph C) loop eL hs hband h0 (fun i t => (h1 i t).symm)
    (fun s i t hm => ?_) _ (disjoint_emptyGraph _) (disjoint_emptyGraph _))
  let Ls : FramedLink (𝓡 3) E3 := ⟨G.1.numLoops, fun i t => loop i (s, t), hband s⟩
  have hd : Disjoint Ls.image (emptyGraph C).1.image := disjoint_emptyGraph Ls
  exact disjoint_left.1 hd (FramedLink.proj_band_mem_image Ls i t) hm

/-- Isotopic graphs have one value. -/
theorem labelledValue_congr (W : A → SimpleClass C → k) {G G' : ClosedGraph A}
    (h : G.IsIsotopic G') : labelledValue k W G = labelledValue k W G' := by
  induction h with
  | rel _ _ h => exact labelledValue_eq_of_isotopyStep W h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An edgeless graph stays edgeless along isotopies. -/
theorem numEdges_eq_of_isIsotopic {G G' : ClosedGraph A}
    (h : G.IsIsotopic G') :
    G.1.numEdges = G'.1.numEdges ∧ G.1.numCoupons = G'.1.numCoupons := by
  induction h with
  | rel _ _ h =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, eE, eC, -⟩ := h
    exact ⟨by simpa using Fintype.card_congr eE, by simpa using Fintype.card_congr eC⟩
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

/-- Loops added to labelled loops are summed over the colours of the latter. -/
theorem labelledValue_withLoops (W : A → SimpleClass C → k) (G : ClosedGraph A)
    (L : FramedLink (𝓡 3) E3) (c : Fin L.numComponents → A) (hd : Disjoint L.image G.1.image) :
    labelledValue k W (withLoops G L c hd) =
      ∑ g : Fin G.1.numLoops → SimpleClass C, (∏ i, W (G.1.loopColour i) (g i)) *
        valueWithLoops k
          (withLoops (emptyGraph C) (loopsOf G) (fun i => (g i).rep) (disjoint_emptyGraph _)) L
          (fun s : SimpleClass C => s.rep) fun i => W (c i) := by
  let U := loopsOf (withLoops G L c hd)
  let e : Fin U.numComponents ≃ Fin (loopsOf G).numComponents ⊕ Fin L.numComponents :=
    finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  have hb : ∀ i, U.band i = Sum.elim (loopsOf G).band L.band (e i) := fun i => by
    change Fin (L.numComponents + G.1.numLoops) at i
    show Fin.append L.band G.1.loop i = Sum.elim G.1.loop L.band (Sum.swap (finSumFinEquiv.symm i))
    induction i using Fin.addCases with
    | left j => simp
    | right j => simp
  refine Eq.trans ?_ (valueWithLoops_eq_sum e hb (disjoint_emptyGraph _) (disjoint_emptyGraph _)
    (fun s : SimpleClass C => s.rep) (fun i => W (G.1.loopColour i)) fun i => W (c i))
  refine congrArg (valueWithLoops k (emptyGraph C) U _) (funext fun i => ?_)
  change Fin (L.numComponents + G.1.numLoops) at i
  show W (Fin.append c G.1.loopColour i) =
    Sum.elim (fun i => W (G.1.loopColour i)) (fun i => W (c i))
      (Sum.swap (finSumFinEquiv.symm i))
  induction i using Fin.addCases with
  | left j => simp
  | right j => simp

omit [Abelian C] [Fintype (SimpleClass C)] [BraidedCategory C] [RibbonCategory C] in
/-- The image of the loops of a graph alone. -/
theorem image_withLoops_emptyGraph (L : FramedLink (𝓡 3) E3) (c : Fin L.numComponents → C) :
    (withLoops (emptyGraph C) L c (disjoint_emptyGraph _)).1.image = L.image := by
  have h : (emptyGraph C).1.image = (∅ : Set E3) := eq_empty_of_forall_notMem fun x hx => by
    rcases hx with hx | hx <;> obtain ⟨e, -⟩ := mem_iUnion.1 hx
    · rcases e with e | e <;> exact e.elim0
    · exact e.elim0
  rw [image_withLoops, h, union_empty]

/-- Carrying a circle depends on the circles alone. -/
theorem carriesStrand_of_band_eq {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [RightRigidCategory B] {f : E3 → E3} {R R' : ClosedGraph A} {S S' : ClosedGraph B}
    {i : Fin R.1.numLoops} {i' : Fin R'.1.numLoops} {j : Fin S.1.numLoops}
    {j' : Fin S'.1.numLoops} (hj : S.1.loop j = R.1.loop i) (hj' : S'.1.loop j' = R'.1.loop i')
    {h : ℝ → ℝ} {s : Set ℝ} {F : ℝ × ℝ → TangentBundle (𝓡 3) E3}
    (hc : EmbeddedRibbonGraph.CarriesStrand f R.1 R'.1 (.inl i) (.inl i') h s F) :
    EmbeddedRibbonGraph.CarriesStrand f S.1 S'.1 (.inl j) (.inl j') h s F := by
  have e : S.1.band (.inl j) = R.1.band (.inl i) := hj
  have e' : S'.1.band (.inl j') = R'.1.band (.inl i') := hj'
  have d : S.1.domain (.inl j) = R.1.domain (.inl i) := rfl
  have d' : S'.1.domain (.inl j') = R'.1.domain (.inl i') := rfl
  unfold EmbeddedRibbonGraph.CarriesStrand EmbeddedRibbonGraph.velocity
    EmbeddedRibbonGraph.curve at hc ⊢
  rw [d, d', e, e']
  exact hc

/-- The weights of labels give the laws of the surgery formula on graphs without edges and
coupons, the red label carrying the dimensions. -/
theorem redLaws_labelledValue [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    (W : A → SimpleClass C → k) (ρ : A) (hρ : ∀ s, W ρ s = qdim k s.rep)
    (hp : gaussSum k C ≠ 0) (hm : gaussSumInv k C ≠ 0) :
    RedLaws (labelledValue k W) ρ (fun G : ClosedGraph A => G.1.numEdges = 0 ∧ G.1.numCoupons = 0)
      (gaussSum k C) (gaussSumInv k C) where
  adm_congr h hA := by
    obtain ⟨h₁, h₂⟩ := numEdges_eq_of_isIsotopic h
    exact ⟨h₁ ▸ hA.1, h₂ ▸ hA.2⟩
  adm_carried h h' hA := by
    obtain ⟨-, eE, eC, -⟩ := h
    obtain ⟨-, eE', eC', -⟩ := h'
    exact ⟨by simpa [hA.1] using Fintype.card_congr (eE'.trans eE.symm),
      by simpa [hA.2] using Fintype.card_congr (eC'.trans eC.symm)⟩
  adm_withLoops L hd hA :=
    ⟨(Nat.zero_add _).trans hA.1, (Nat.zero_add _).trans hA.2⟩
  value_congr h _ := labelledValue_congr W h
  value_reverse G L s hd hd' hA := by
    rw [labelledValue_withLoops, labelledValue_withLoops]
    refine Finset.sum_congr rfl fun g _ => congrArg (_ * ·) ?_
    simp only [funext hρ]
    have him := image_withLoops_emptyGraph (C := C) (loopsOf G) fun i => (g i).rep
    exact valueWithLoops_reverse _ rfl rfl L s
      (him.symm ▸ hd.mono_right (image_loopsOf_subset G))
      (him.symm ▸ hd'.mono_right (image_loopsOf_subset G))
  blowDown R R' ε hε K hK hcirc hf hwall hR hd hA := by
    classical
    obtain ⟨eL, eE, eC, hcol, hE, hC, hcoup, hloop, hedge⟩ := hR
    rw [labelledValue_withLoops, labelledValue, valueWithLoops_of_disjoint (disjoint_emptyGraph _),
      Finset.mul_sum]
    refine Fintype.sum_equiv (eL.arrowCongr (Equiv.refl (SimpleClass C))) _ _ fun g => ?_
    rw [mul_left_comm]
    refine congrArg₂ (· * ·) (Fintype.prod_equiv eL _ _ fun i => by simp [hcol]) ?_
    simp only [funext hρ]
    have him := image_withLoops_emptyGraph (C := C) (loopsOf R) fun i => (g i).rep
    refine valueWithLoops_blowDown _ _ ε hε K hK hcirc hf
      (him.symm ▸ hwall.mono_left (image_loopsOf_subset R)) ?_
    refine ⟨eL, Equiv.refl _, Equiv.refl _, fun i => ?_, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => ?_, fun i => i.elim0⟩
    · refine (Fin.append_left (fun j => (g (eL.symm j)).rep) (emptyGraph C).1.loopColour
        (eL i)).trans (Eq.trans ?_
          (Fin.append_left (fun j => (g j).rep) (emptyGraph C).1.loopColour i).symm)
      exact congrArg (fun x => (g x).rep) (eL.symm_apply_apply i)
    · obtain ⟨h, F, hc, hper⟩ := hloop i
      exact ⟨h, F, carriesStrand_of_band_eq (Fin.append_left _ _ i)
        (Fin.append_left _ _ (eL i)) hc, hper⟩
  dp_ne_zero := hp
  dm_ne_zero := hm

end HandleCalculus

end
