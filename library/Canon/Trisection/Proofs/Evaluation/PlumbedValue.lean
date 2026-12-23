/-
The value of read data as the number of a plumbed link beside the circles of its dots.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraCharacters
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair
import Canon.Trisection.Proofs.Algebra.RepSetting
import Canon.Trisection.Proofs.Evaluation.PlumbedPassages

/-!
# The value of read data

A link read as data in handle form, with the circles of its dots, has as weighted value the bead
value of the link of the data.  So the code of the data has, up to a power of the dimension, the
number of the circles in the Kirby colour beside the link in the image colour.

## Main results

* `HandleCalculus.IsPlumbedReading.meets_once`: the data list every meeting once.
* `HandleCalculus.IsPlumbedReading.weightedValue_dottedFramedLink`: the bead value.
* `HandleCalculus.IsPlumbedReading.value_eq_pow_mul_pairSum`: the value of the code.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped TensorProduct

namespace HandleCalculus

open Canon (SimpleClass SpatialFramedLink qdim)
open Canon.RibbonValue (weightedValue weightedValue_eq_sum_eval)

universe u

/-- Renumbered components keep the bead value. -/
theorem gaussValue_comp_equiv {k A J C I I' : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [Fintype J] [Fintype C] [DecidableEq C] [Fintype I] [Fintype I'] (e : I ≃ I') (ρ : J → A × A)
    (ε : C → Bool) (L : I' → List (C × Bool)) (μ : I' → A →ₗ[k] k) :
    gaussValue ρ ε (L ∘ e) (μ ∘ e) = gaussValue ρ ε L μ :=
  Finset.sum_congr rfl fun _ _ => Fintype.prod_equiv e _ _ fun _ => rfl

variable {p q : ℕ} {P : PlumbingCharts (p + q)} {M : Canon.Link}
  {F : HandleForm p q M.numComponents} {place : F.Meet → Fin M.numComponents × ℝ}

/-- Lists with given members in strict order, those of different lists in different fibres, hold
every member once. -/
theorem once_of_sorted_fibres {α : Type*} {g : ℕ} (L : Fin g → List α)
    (pos : α → Fin g × ℝ) (hsort : ∀ j, (L j).Pairwise fun x y => (pos x).2 < (pos y).2)
    (hmem : ∀ j x, x ∈ L j ↔ (pos x).1 = j) :
    (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten := by
  refine ⟨List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij x hi hj => ?_⟩,
    fun x => List.mem_flatten.2 ⟨L (pos x).1, List.mem_ofFn.2 ⟨_, rfl⟩, (hmem _ x).2 rfl⟩⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    exact (hsort j).imp fun h e => h.ne (congrArg (fun x => (pos x).2) e)
  · exact hij.ne (((hmem i x).1 hi).symm.trans ((hmem j x).1 hj))

namespace IsPlumbedReading

variable (hR : IsPlumbedReading P M F place)
include hR

/-- The data list every meeting once. -/
theorem meets_once :
    (List.ofFn F.meets).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn F.meets).flatten :=
  once_of_sorted_fibres F.meets place hR.meets_sorted hR.mem_meets

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]
  [Canon.HasScalarEnd_o k (𝟙_ (Hopf.FDRep k (Hopf.DrinfeldDouble k H)))]
  (hv : Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H)
    (Hopf.drinfeldElement k (Hopf.DrinfeldDouble.rMatrix k H)))

/-- **The weighted value of a read link with the circles of its dots is the bead value of the link
of the data**, the circles weighted by the trace form. -/
theorem weightedValue_dottedFramedLink {ι : Type*} [Fintype ι]
    (col : ι → Hopf.FDRep k (Hopf.DrinfeldDouble k H))
    (w : Fin (M.numComponents + q) → ι → k)
    (hw : ∀ i, ∑ a, w (Fin.natAdd M.numComponents i) a •
        (LinearMap.trace k (col a).V ∘ₗ (col a).ρ.toLinearMap) =
      LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
        LinearMap.mul k (Hopf.DrinfeldDouble k H))
    {J : Type*} [Fintype J] (ρ : J → Hopf.DrinfeldDouble k H × Hopf.DrinfeldDouble k H)
    (hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = Hopf.DrinfeldDouble.rMatrix k H) :
    (letI : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory _ (Hopf.FDRep.ribbonCategory hv).2
    weightedValue k (hR.isPlumbed.dottedFramedLink dottedHandle (Fin.natAdd_injective q p))
      col w) =
      gaussValue ρ F.positive (Sum.elim F.strand F.circle)
        (Sum.elim
          (fun j => ∑ a, w (Fin.castAdd q j) a •
            (LinearMap.trace k (col a).V ∘ₗ (col a).ρ.toLinearMap))
          fun _ => LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
            LinearMap.mul k (Hopf.DrinfeldDouble k H)) := by
  classical
  obtain ⟨E, placeX, hX⟩ := hR.exists_extendedReading
  obtain ⟨θ, tp, td, e, η, -, hS⟩ := hX.isArcPoints.exists_squeezeStage
  have hu : 1 - e ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hS.mem.2], by linarith [hS.mem.1]⟩
  let : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let := TensorCat.toOtherRibbonCategory _ (Hopf.FDRep.ribbonCategory hv).2
  have hb : Canon.balancedElement hv.toOther = 1 := by
    simp [Canon.balancedElement, ← Hopf.drinfeldElement_eq_other]
  refine (weightedValue_eq_of_isIsotopicVia
    (hR.isPlumbed.isIsotopicVia_squeezedLink dottedHandle (Fin.natAdd_injective q p) (1 - e) hu)
    col w).trans ?_
  refine ((hX.hasPassageSystem hR hS hu).weightedValue_eq_gaussValue hv
    (Hopf.FDRep.ribbonCategory hv).2 hb
    (Hopf.DrinfeldDouble.isInvolutory k H (Hopf.isInvolutory_of_isSemisimpleRing k H)) ρ hρ
    (hR.isPlumbed.immersed_squeezedLink dottedHandle _ _ hu) (Fin.append E.strand E.circle)
    (hX.lists_sorted hR hS) hX.mem_lists col w).trans ?_
  refine Eq.trans ?_ (E.gaussValue_eq hR.alphaFirst_eq
    (once_of_sorted_fibres E.meets (Sum.elim place placeX) hX.meets_sorted hX.mem_meets) ρ hρ _)
  refine (gaussValue_comp_equiv finSumFinEquiv ρ E.positive (Fin.append E.strand E.circle)
    _).symm.trans (congrArg₂ (fun L μ => gaussValue ρ E.positive L μ) (funext fun i => ?_)
      (funext fun i => ?_))
  · rcases i with j | i
    exacts [Fin.append_left _ _ j, Fin.append_right _ _ i]
  · rcases i with j | i
    exacts [rfl, hw i]

variable {K : Type u} [Ring K] [HopfAlgebra k K] [FiniteDimensional k K] [IsSemisimpleRing K]
  (φ : Hopf.DrinfeldDouble k H →ₐc[k] K) (hg : Hopf.IsPivotalElem k (1 : K))

/-- **The value of the code of read data** is a power of the dimension times the number of the
circles of the dots in the Kirby colour beside the link in the image colour, for any framed links
isotopic together to the read link with these circles. -/
theorem value_eq_pow_mul_pairSum
    [Fintype (SimpleClass (Hopf.FDRep k (Hopf.DrinfeldDouble k H)))]
    {F' K' : SpatialFramedLink} (hKF : K'.IsApart F')
    (eK : Fin K'.numComponents ≃ Fin M.numComponents) (eF : Fin F'.numComponents ≃ Fin q)
    (hiso : (K'.join F' hKF).IsIsotopicVia
      (hR.isPlumbed.dottedFramedLink dottedHandle (Fin.natAdd_injective q p))
      (finSumFinEquiv.symm.trans ((eK.sumCongr eF).trans finSumFinEquiv))) :
    F.code.value (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
        (Hopf.doubleTriplet φ).pairCA (Hopf.regularElement k (Hopf.doubleTriplet φ).algA)
        (Hopf.regularElement k (Hopf.doubleTriplet φ).algB)
        (Hopf.regularElement k (Hopf.doubleTriplet φ).algC) =
      (Module.finrank k H : k) ^ p *
        (haveI := isSemisimpleRing_double (k := k) (H := H)
        letI := abelianFDRep (k := k) (A := Hopf.DrinfeldDouble k H)
        letI : RigidCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) := Hopf.FDRep.rigidCategory
        letI : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
          (Hopf.FDRep.ribbonCategory hv).1.1
        letI := TensorCat.toOtherRibbonCategory _ (Hopf.FDRep.ribbonCategory hv).2
        letI : PivotalCategoryB (Hopf.FDRep k K) := Hopf.FDRep.pivotalCategory hg
        pairSum k F' K' fun _ a => Dichromatic.imageKirbyColour k
          (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble k H →ₐ[k] K))
          (TensorCat.otherSimpleClassEquiv a)) := by
  classical
  obtain ⟨J, hJ⟩ := TensorProduct.exists_finset (Hopf.DrinfeldDouble.rMatrix k H)
  let ρ : J → Hopf.DrinfeldDouble k H × Hopf.DrinfeldDouble k H := Subtype.val
  have hρ : ∑ j, (ρ j).1 ⊗ₜ[k] (ρ j).2 = Hopf.DrinfeldDouble.rMatrix k H :=
    (Finset.sum_coe_sort J fun j => j.1 ⊗ₜ[k] j.2).trans hJ.symm
  rw [F.value_doubleTriplet_eq_gaussValue φ hR.meets_once ρ hρ]
  refine congrArg (_ * ·) ?_
  have := isSemisimpleRing_double (k := k) (H := H)
  let := abelianFDRep (k := k) (A := Hopf.DrinfeldDouble k H)
  let : RigidCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let := TensorCat.toOtherRibbonCategory _ (Hopf.FDRep.ribbonCategory hv).2
  let : PivotalCategoryB (Hopf.FDRep k K) := Hopf.FDRep.pivotalCategory hg
  have : Fintype (TensorCat.SimpleClass (Hopf.FDRep k (Hopf.DrinfeldDouble k H))) :=
    Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
  obtain ⟨d, hd⟩ := (K'.join F' hKF).exists_isNumberedDiagram
  let σ : Fin (K'.join F' hKF).numComponents ≃ Fin (M.numComponents + q) :=
    finSumFinEquiv.symm.trans ((eK.sumCongr eF).trans finSumFinEquiv)
  let W : Fin (K'.join F' hKF).numComponents →
      SimpleClass (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) → k :=
    Fin.append (fun _ a => Dichromatic.imageKirbyColour k
      (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble k H →ₐ[k] K))
      (TensorCat.otherSimpleClassEquiv a)) fun _ s => qdim k s.rep
  have hl : ∀ j, W (σ.symm (Fin.castAdd q j)) = fun a => Dichromatic.imageKirbyColour k
      (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble k H →ₐ[k] K))
      (TensorCat.otherSimpleClassEquiv a) := fun j => by
    show W (finSumFinEquiv ((eK.sumCongr eF).symm (finSumFinEquiv.symm (Fin.castAdd q j)))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact Fin.append_left _ _ _
  have hr : ∀ i, W (σ.symm (Fin.natAdd M.numComponents i)) = fun s => qdim k s.rep := fun i => by
    show W (finSumFinEquiv ((eK.sumCongr eF).symm
      (finSumFinEquiv.symm (Fin.natAdd M.numComponents i)))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact Fin.append_right _ _ _
  have hforms : ∀ s : SimpleClass (Hopf.FDRep k (Hopf.DrinfeldDouble k H)),
      (TensorCat.otherSimpleClassEquiv s).out = s.rep := TensorCat.out_otherSimpleClassEquiv
  have hcircle : ∀ i, ∑ a, W (σ.symm (Fin.natAdd M.numComponents i)) a •
      (LinearMap.trace k a.rep.V ∘ₗ a.rep.ρ.toLinearMap) =
        LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
          LinearMap.mul k (Hopf.DrinfeldDouble k H) := fun i => LinearMap.ext fun x => by
    rw [hr, LinearMap.sum_apply]
    refine (Fintype.sum_equiv TensorCat.otherSimpleClassEquiv _ _ fun s => ?_).trans
      (sum_ribbonScalarDim_mul_trace hv x)
    rw [LinearMap.smul_apply, smul_eq_mul, hforms,
      ← TensorCat.qdim_eq_ribbonScalarDim k (Hopf.FDRep.ribbonCategory hv).2]
    rfl
  have hstrand : ∀ j, ∑ a, W (σ.symm (Fin.castAdd q j)) a •
      (LinearMap.trace k a.rep.V ∘ₗ a.rep.ρ.toLinearMap) =
        (LinearMap.trace k K ∘ₗ LinearMap.mul k K) ∘ₗ
          (φ : Hopf.DrinfeldDouble k H →ₗ[k] K) := fun j => LinearMap.ext fun x => by
    rw [hl, LinearMap.sum_apply]
    refine (Fintype.sum_equiv TensorCat.otherSimpleClassEquiv _ _ fun s => ?_).trans
      (sum_imageKirbyColour_mul_trace (φ : Hopf.DrinfeldDouble k H →ₐ[k] K) hg x)
    rw [LinearMap.smul_apply, smul_eq_mul, hforms]
    rfl
  symm
  rw [pairSum_eq_weightedSum _ hKF hd]
  refine Eq.trans ?_ (congrArg (fun ψ => gaussValue ρ F.positive (Sum.elim F.strand F.circle)
    (Sum.elim ψ fun _ => _)) (funext hstrand))
  refine Eq.trans ?_ (hR.weightedValue_dottedFramedLink hv (fun s => s.rep)
    (fun i => W (σ.symm i)) hcircle ρ hρ)
  refine Eq.trans ?_ (weightedValue_eq_of_isIsotopicVia hiso (fun s => s.rep) fun i =>
    W (σ.symm i))
  have hsum : weightedValue k (K'.join F' hKF)
      (fun s : SimpleClass (Hopf.FDRep k (Hopf.DrinfeldDouble k H)) => s.rep) W =
        weightedSum W d := by
    rw [weightedValue_eq_sum_eval (K'.join F' hKF) hd _ W, weightedSum]
    exact Finset.sum_congr (Finset.ext fun f =>
      iff_of_true (@Finset.mem_univ _ (_) _) (@Finset.mem_univ _ (_) _)) fun f _ => rfl
  refine hsum.symm.trans (congrArg (weightedValue k (K'.join F' hKF) _) ?_)
  exact (funext fun i => congrArg W (σ.symm_apply_apply i)).symm

end IsPlumbedReading

end HandleCalculus

end
