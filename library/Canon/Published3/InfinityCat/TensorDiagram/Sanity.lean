/-
Tests for diagrams of tensor products.
-/
import Canon.Lemmas.InfinityCat.TruthValuesFibration
import Canon.Published3.InfinityCat.TensorDiagram

/-!
# Tests for `Published3.IsTensorDiagram`

* On the families of `n` objects, a functor that gives their tensor product is such a diagram.
* The condition is stable under the restriction of the two diagrams along a map.
* In the symmetric monoidal ∞-category of truth values, with disjunction as tensor product, the
  values are the disjunctions of the members of the families.
-/

namespace Published3.TensorDiagramSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open _root_.InfinityCat

universe w

variable {K L V : SSet.{w}} {q : V ⟶ NFin.{w}}

/-- Example: on the families of `n` objects a tensor product functor is a diagram of tensor
products. -/
theorem isTensorDiagram_of_isAssociatedFunctor {n : ℕ}
    {F : (fibre q (NFin.pt n) : SSet.{w}) ⟶ (underlying q : SSet.{w})}
    (hF : IsAssociatedFunctor q (NFin.fold n) F) : IsTensorDiagram q (fibre q (NFin.pt n)).ι F := by
  obtain ⟨h, ⟨hq, hc⟩, h0, h1⟩ := hF
  refine ⟨h, h0, h1, fun k => ⟨hc k, n, ?_⟩⟩
  have h2 : (lift (const k) (𝟙 Δ[1]) ≫ h) ≫ q = SSet.yonedaEquiv.symm (NFin.fold n).edge := by
    rw [Category.assoc, hq, lift_snd_assoc, Category.id_comp]
  exact (congrArg SSet.yonedaEquiv h2).trans (Equiv.apply_symm_apply _ _)

/-- Property: restriction along a map of diagrams. -/
theorem IsTensorDiagram.precomp {f : K ⟶ V} {D : K ⟶ (underlying q : SSet.{w})}
    (h : IsTensorDiagram q f D) (g : L ⟶ K) : IsTensorDiagram q (g ≫ f) (g ≫ D) := by
  obtain ⟨H, h0, h1, hk⟩ := h
  refine ⟨g ▷ Δ[1] ≫ H, ?_, ?_, fun l => ?_⟩
  · rw [ι₀_comp_assoc, h0]
  · rw [ι₁_comp_assoc, h1, Category.assoc]
  · have h2 : lift (const l) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ H = lift (const (g.app _ l)) (𝟙 Δ[1]) ≫ H := by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
    rw [h2]
    exact hk _

/-- Property: for the truth values, with disjunction as tensor product, the value of `D` at `k` is
the disjunction of the members of the family `f k`. -/
theorem val_iff {f : K ⟶ nerve PropFam.{w}} {D : K ⟶ (underlying PropFam.proj.{w} : SSet.{w})}
    (h : IsTensorDiagram PropFam.proj f D) (k : K _⦋0⦌) :
    PropFam.val (D.app _ k) ↔ (nerveEquiv (f.app _ k)).any := by
  obtain ⟨H, h0, h1, hk⟩ := h
  obtain ⟨hc, n, hn⟩ := hk k
  have e1 := δ_one_component H k
  have e0 := δ_zero_component H k
  rw [h0] at e1
  rw [h1] at e0
  have hf : f.app _ k ∈ (fibre PropFam.proj.{w} (NFin.pt n)).obj _ := by
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    rw [← e1, δ_naturality_apply, hn]
    exact (NFin.fold n).src_eq
  obtain ⟨p, hp⟩ := PropFam.exists_nerveEquiv_eq_of ⟨f.app _ k, hf⟩
  have h2 := PropFam.δ_zero_eq_of_isCoCartesianEdge (FinPtd.fold n) p _
    ((congrArg nerveEquiv e1).trans hp) hn hc
  refine (PropFam.val_iff_of_nerveEquiv_eq ((congrArg nerveEquiv e0).symm.trans h2)).trans ?_
  refine Iff.trans ?_ (iff_of_eq (congrArg PropFam.any hp)).symm
  exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, rfl, ha⟩⟩

/-- Non-example: the tensor product of a true and a false proposition is not the second one. -/
theorem not_isTensorDiagram_factor : ¬ IsTensorDiagram PropFam.proj.{0} (K := Δ[0])
    (const (nerveEquiv.symm (PropFam.of (m := 2) fun i => i = 0)))
    (PropFam.lift (fun _ => False) fun _ h => h) := fun h =>
  (PropFam.val_lift_app (X := Δ[0]) (fun _ => False) (fun _ h => h)
    (stdSimplex.obj₀Equiv.symm 0)).1 ((val_iff h _).2 ⟨(0 : Fin 2), rfl⟩)

/-- Non-example: the tensor product of two false propositions is not a true one, although they
imply it. -/
theorem not_isTensorDiagram_bound : ¬ IsTensorDiagram PropFam.proj.{0} (K := Δ[0])
    (const (nerveEquiv.symm (PropFam.of (m := 2) fun _ => False)))
    (PropFam.lift (fun _ => True) fun _ h => h) := fun h =>
  ((val_iff h (stdSimplex.obj₀Equiv.symm 0)).1 ((PropFam.val_lift_app (X := Δ[0]) (fun _ => True)
    (fun _ h => h) _).2 trivial)).elim fun _ h => h

end Published3.TensorDiagramSanity
