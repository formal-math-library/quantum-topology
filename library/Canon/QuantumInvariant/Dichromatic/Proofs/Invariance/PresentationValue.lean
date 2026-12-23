/-
The weighted sum of a presentation read as a link with loops beside it.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair

/-!
# Dotted links as loops beside an unlink

If a dotted framed link of the 3-sphere is, up to directions, two links in space beside each
other, the first for the dots, its weighted sum is the number of the first in the Kirby colour
with the second beside it.

## Main results

* `HandleCalculus.isIsotopicVia_join_comm`: the order of two parts does not matter.
* `HandleCalculus.linkSum_eq_pairSum`: the weighted sum of the dotted link.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open Canon
open scoped Manifold ContDiff

namespace HandleCalculus

universe w v u

/-- Two parts in the other order are isotopic through the flip of the numbers. -/
theorem isIsotopicVia_join_comm {F G : SpatialFramedLink} (h : F.IsApart G) :
    (F.join G h).IsIsotopicVia (G.join F h.symm) finAddFlip := by
  refine ⟨.refl, fun _ => .id, fun i t => ?_, fun i => ?_⟩
  · induction i using Fin.addCases <;>
      simp only [SpatialFramedLink.join, AmbientIsotopy.refl, CircleReparam.id, Fin.append_left,
        Fin.append_right]
    · erw [finAddFlip_apply_castAdd, Fin.append_right]
    · erw [finAddFlip_apply_natAdd, Fin.append_left]
  · induction i using Fin.addCases <;>
      simp only [SpatialFramedLink.join, AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
        ContinuousLinearMap.coe_id', id_eq, Fin.append_left, Fin.append_right]
    · erw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_right]
      exact (F.isFraming _).homotopic_refl
    · erw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_left]
      exact (G.isFraming _).homotopic_refl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]

/-- **The weighted sum of a dotted link is the number of the dots in the Kirby colour with the
other components beside them.** -/
theorem linkSum_eq_pairSum {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {d : Set (Fin n)} {F K : SpatialFramedLink} (hFK : F.IsApart K) (ε : Fin n → Bool)
    (a : Fin n ≃ Fin (F.join K hFK).numComponents)
    (hL : SpatialModel ⟨L.toLink.reorient ε, L.framing⟩ (F.join K hFK) a)
    (hd : ∀ i, i ∈ d ↔ (a i).val < F.numComponents) (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) (u : SimpleClass C → k)
    (hu : ∀ s, u (t s) = u s) (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) :
    linkSum (dotWeights d (fun s : SimpleClass C => qdim k s.rep) u) L =
      pairSum k F K (fun _ => u) := by
  set v : SimpleClass C → k := fun s => qdim k s.rep
  set W := dotWeights d v u
  have hW : ∀ i s, W i (t s) = W i s := fun i s => by
    by_cases hi : i ∈ d
    · simp only [W, dotWeights_of_mem _ _ hi]
      exact hv s
    · simp only [W, dotWeights_of_not_mem _ _ hi]
      exact hu s
  set L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
    ⟨L.toLink.reorient ε, L.framing⟩
  have hrev : linkSum (W ∘ Equiv.refl (Fin n)) L' = linkSum W L :=
    linkSum_eq_of_reorient W t ht (Equiv.refl _) ε
      (Knot.Link.IsotopicB.refl _) (fun _ => rfl) fun j _ s => hW j s
  obtain ⟨dFK, hdFK⟩ := (F.join K hFK).exists_isNumberedDiagram
  obtain ⟨dKF, hdKF⟩ := (K.join F hFK.symm).exists_isNumberedDiagram
  refine hrev.symm.trans ((linkSum_eq (W ∘ Equiv.refl _) hL hdFK).trans ?_)
  refine Eq.trans ?_ (pairSum_eq_weightedSum (fun _ => u) hFK.symm hdKF).symm
  refine Eq.trans ?_ (weightedSum_eq_of_isIsotopicVia (isIsotopicVia_join_comm hFK)
    (Fin.append (fun _ => u) fun _ => v) hdFK hdKF)
  refine congrArg (fun W' => weightedSum W' dFK) (funext fun i => ?_)
  obtain ⟨p, rfl⟩ := a.surjective i
  show W (a.symm (a p)) = Fin.append (fun _ => u) (fun _ => v) (finAddFlip (a p))
  rw [a.symm_apply_apply]
  by_cases hp : p ∈ d
  · obtain ⟨q, hq⟩ : ∃ q : Fin F.numComponents, a p = Fin.castAdd K.numComponents q :=
      ⟨⟨(a p).val, (hd p).1 hp⟩, Fin.ext rfl⟩
    rw [hq]
    erw [finAddFlip_apply_castAdd, Fin.append_right]
    exact dotWeights_of_mem _ _ hp
  · obtain ⟨q, hq⟩ : ∃ q : Fin K.numComponents, a p = Fin.natAdd F.numComponents q := by
      have hle : F.numComponents ≤ (a p).val := not_lt.1 fun hlt => hp ((hd p).2 hlt)
      have hlt : (a p).val < F.numComponents + K.numComponents := (a p).isLt
      exact ⟨⟨(a p).val - F.numComponents, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [hq]
    erw [finAddFlip_apply_natAdd, Fin.append_left]
    exact dotWeights_of_not_mem _ _ hp

end HandleCalculus

end
