import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Consecutive
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.Criterion
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.EndCounts
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Algebra

/-!
# The basis of a surface with three boundary edges by increasing states

Suppose that tangles of a class `P`, whose arcs join different edges and which are fixed up to
isotopy by their numbers of ends, span keeping bounds on the ends, and that a linear map to the
tensor square of `O_q(SL(2))` sends each tangle into the filtration at its numbers of ends on two
edges and reaches every monomial within these bounds. Then the stated members of `P` with
increasing states form a basis, one for each numbers of ends and of signs `+`.

## Main results

* `Canon.Skein.IsEdgeSystem.exists_adaptedBasis`
-/

noncomputable section

open Set Function Submodule
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein

open QuantumTrace (SideCounts squareSpan squareMonomial squareDegree)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {u q : Rˣ}

/-- The members with increasing states of a spanning class of tangles, fixed by their ends, form a
basis adapted to the numbers of ends, with one member for the numbers of each of them. -/
theorem IsEdgeSystem.exists_adaptedBasis {y : Fin 3 → F} (hy : IsEdgeSystem y)
    (P : Tangle F → Prop)
    (hspan : ∀ α : StatedTangle F, StatedSkeinAlgebra.mk o u α ∈ span R {x | ∃ β : StatedTangle F,
      P β.toTangle ∧ (∀ z, β.endsOn z ≤ α.endsOn z) ∧ β.numArcs ≤ α.numArcs ∧
        x = StatedSkeinAlgebra.mk o u β})
    (harcs : ∀ T, P T → ∀ i,
      ¬SameBoundaryEdge (T.endPoint (i, false)).proj.1 (T.endPoint (i, true)).proj.1)
    (huniq : ∀ T T', P T → P T' → T.endsOn = T'.endsOn → T.IsIsotopic T')
    (f : StatedSkeinAlgebra o u →ₗ[R] CoordinateSL2 (q ^ 4) ⊗[R] CoordinateSL2 (q ^ 4))
    (hval : ∀ γ : StatedTangle F, f (StatedSkeinAlgebra.mk o u γ) ∈
      squareSpan q (γ.endsOn (y 1), γ.endsOn (y 2)))
    (hmono : ∀ i, squareMonomial q i ∈ (span R {x | ∃ γ : StatedTangle F,
      (γ.endsOn (y 1), γ.endsOn (y 2)) ≤ squareDegree i ∧
        x = StatedSkeinAlgebra.mk o u γ}).map f) :
    ∃ (κ : Type) (D : κ → StatedTangle F),
      LinearIndependent R (fun x => StatedSkeinAlgebra.mk o u (D x)) ∧
      span R (range fun x => StatedSkeinAlgebra.mk o u (D x)) = ⊤ ∧
      (∀ γ : StatedTangle F, StatedSkeinAlgebra.mk o u γ ∈
        span R ((fun x => StatedSkeinAlgebra.mk o u (D x)) '' {x | (D x).endsOn ≤ γ.endsOn})) ∧
      (Injective fun x => ((D x).endsOn, (D x).plusOn)) ∧
      ∀ β : StatedTangle F, P β.toTangle → β.IsIncreasing → ∃ x,
        (D x).endsOn = β.endsOn ∧ (D x).plusOn = β.plusOn ∧
          StatedSkeinAlgebra.mk o u (D x) = StatedSkeinAlgebra.mk o u β := by
  classical
  let M : SideCounts → Prop := fun x => ∃ β : StatedTangle F, P β.toTangle ∧ β.IsIncreasing ∧
    (fun j => β.endsOn (y j)) = x.1.1 ∧ (fun j => β.plusOn (y j)) = x.1.2
  let D : {x // M x} → StatedTangle F := fun x => x.2.choose
  have hD : ∀ x : {x // M x}, P (D x).toTangle ∧ (D x).IsIncreasing ∧
      (fun j => (D x).endsOn (y j)) = x.1.1.1 ∧ (fun j => (D x).plusOn (y j)) = x.1.1.2 :=
    fun x => x.2.choose_spec
  -- the member with the numbers of a given one has the same class
  have hmem : ∀ β : StatedTangle F, P β.toTangle → β.IsIncreasing → ∃ x : {x // M x},
      (D x).endsOn = β.endsOn ∧ (D x).plusOn = β.plusOn ∧
        StatedSkeinAlgebra.mk o u (D x) = StatedSkeinAlgebra.mk o u β := by
    intro β hP hinc
    obtain ⟨x, hn, hm⟩ := hy.exists_sideCounts (harcs _ hP)
    let x' : {x // M x} := ⟨x, β, hP, hinc, hn.symm, hm.symm⟩
    obtain ⟨hP', hinc', hn', hm'⟩ := hD x'
    have he : (D x').endsOn = β.endsOn :=
      hy.endsOn_eq_iff.2 fun j => (congrFun hn' j).trans (congrFun hn j)
    have hp : (D x').plusOn = β.plusOn :=
      hy.plusOn_eq_iff.2 fun j => (congrFun hm' j).trans (congrFun hm j)
    exact ⟨x', he, hp, StatedSkeinAlgebra.mk_congr
      (hinc'.isIsotopic hinc (huniq _ _ hP' hP he) (congrFun hp))⟩
  have hbound : ∀ γ : StatedTangle F, StatedSkeinAlgebra.mk o u γ ∈
      span R ((fun x => StatedSkeinAlgebra.mk o u (D x)) '' {x | (D x).endsOn ≤ γ.endsOn}) := by
    intro γ
    refine span_le.2 ?_ (StatedSkeinAlgebra.mk_mem_span_increasing_of_span o u P hspan γ)
    rintro _ ⟨β, hP, hinc, hle, -, rfl⟩
    obtain ⟨x, hx, -, e⟩ := hmem β hP hinc
    exact subset_span ⟨x, hx.trans_le hle, e⟩
  have htop : span R (range fun x => StatedSkeinAlgebra.mk o u (D x)) = ⊤ := by
    refine eq_top_iff'.2 fun z => StatedSkeinAlgebra.induction_mk z
      (fun γ => span_mono (image_subset_range _ _) (hbound γ)) (fun _ _ => add_mem)
      fun c _ => smul_mem _ c
  -- the whole family, with zero where there is no member
  let E : SideCounts → StatedSkeinAlgebra o u := fun x =>
    if h : M x then StatedSkeinAlgebra.mk o u (D ⟨x, h⟩) else 0
  have hE : ∀ x : {x // M x}, E x = StatedSkeinAlgebra.mk o u (D x) := fun x => dif_pos x.2
  have hbi : ∀ x : {x // M x}, ((D x).endsOn (y 1), (D x).endsOn (y 2)) = x.1.bidegree :=
    fun x => Prod.ext (congrFun (hD x).2.2.1 1) (congrFun (hD x).2.2.1 2)
  obtain ⟨hli, -⟩ := QuantumTrace.bijective_of_span_squareSpan q (D := E)
    (β := SideCounts.bidegree) (f := f) QuantumTrace.natCard_sideCounts
    (fun x => by
      by_cases h : M x
      · rw [show E x = _ from hE ⟨x, h⟩, ← hbi ⟨x, h⟩]
        exact hval _
      · simp [E, h])
    (fun i => by
      refine map_mono (span_le.2 ?_) (hmono i)
      rintro _ ⟨γ, hγ, rfl⟩
      refine span_mono ?_ (hbound γ)
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x.1, ?_, hE x⟩
      rw [mem_ofPred_eq, ← hbi x]
      exact le_trans ⟨hx (y 1), hx (y 2)⟩ hγ)
    (eq_top_iff.2 (htop ▸ span_mono (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x.1, hE x⟩)))
  refine ⟨{x // M x}, D, ?_, htop, hbound, fun x x' e => ?_, hmem⟩
  · have := hli.comp _ (Subtype.val_injective (p := M))
    rwa [show E ∘ Subtype.val = fun x : {x // M x} => StatedSkeinAlgebra.mk o u (D x) from
      funext hE] at this
  · have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · rw [← (hD x).2.2.1, ← (hD x').2.2.1]
      exact funext fun j => congrFun h₁ _
    · rw [← (hD x).2.2.2, ← (hD x').2.2.2]
      exact funext fun j => congrFun h₂ _

end Canon.Skein

end
