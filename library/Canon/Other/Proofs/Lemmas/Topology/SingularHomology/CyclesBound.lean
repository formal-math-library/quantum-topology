import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FirstCohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LoopGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Annihilator

/-!
# One-cycles bound when the abelianised fundamental group is trivial

In a path connected space with trivial abelianised fundamental group every integral one-cycle is a
boundary, and then so is every one-cycle with coefficients in a commutative ring.

## Main results

* `Canon.exists_boundary_eq_of_subsingleton_abelianized`
* `Canon.exists_boundary_eq_of_int`
-/

noncomputable section

open Finsupp Set

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The cycle of a null-homotopic loop bounds. -/
lemma exists_boundary_eq_single_of_homotopic_refl {x : X} {p : Path x x}
    (h : p.Homotopic (Path.refl x)) :
    ∃ w, (EdgeTwist.trivial X ℤ).boundary 1 w = single (Hurewicz.pathSimplex p) 1 := by
  obtain ⟨f, g, f0, f2, g0, g2, e⟩ := Hurewicz.exists_triangles_homotopic h
  let c : SingularSimplex X 2 := ContinuousMap.const _ x
  have hb : ∀ s : SingularSimplex X 2, (EdgeTwist.trivial X ℤ).boundary 1 (single s 1) =
      single (s.face 0) 1 - single (s.face 1) 1 + single (s.face 2) 1 := fun s => by
    simp [EdgeTwist.boundary, EdgeTwist.trivial, EdgeTwist.height, EdgeTwist.segment,
      Fin.sum_univ_three, sub_eq_add_neg]
  have hface : ∀ (s : SingularSimplex X 2) (i : Fin 3),
      s.face i = s.comp (Hurewicz.face i) := fun _ _ => rfl
  have hc : ∀ i : Fin 3, c.face i = Hurewicz.pathSimplex (Path.refl x) := fun i => by
    ext u
    simp [c, Hurewicz.pathSimplex, SingularSimplex.face]
  refine ⟨single f 1 - single g 1 + single c 1, ?_⟩
  rw [map_add, map_sub, hb, hb, hb, hc, hc, hc, hface, hface, hface, hface, hface, hface, f0, f2,
    g0, g2, e]
  abel

/-- In a path connected space with trivial abelianised fundamental group the integral one-cycles
bound. -/
theorem exists_boundary_eq_of_subsingleton_abelianized [PathConnectedSpace X] {x : X}
    [Subsingleton (AbelianizedFundamentalGroup X x)] {z : TwistedChains X ℤ 1}
    (hz : (EdgeTwist.trivial X ℤ).boundary 0 z = 0) :
    ∃ w, (EdgeTwist.trivial X ℤ).boundary 1 w = z := by
  obtain ⟨p, hp, hgen⟩ := exists_loop_generator (t := (1 : FundamentalGroup X x))
    (Subgroup.eq_top_iff' _ |>.2 fun a => by
      rw [show a = Abelianization.of (1 : FundamentalGroup X x) from
        Additive.ofMul.injective (Subsingleton.elim _ _)]
      exact Subgroup.mem_zpowers _)
  obtain ⟨n, w, rfl⟩ := hgen z hz
  obtain ⟨v, hv⟩ := exists_boundary_eq_single_of_homotopic_refl (p := p)
    (Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath hp))
  exact ⟨n • v + w, by rw [map_add, map_zsmul, hv]⟩

/-- When the integral one-cycles of a path connected space bound, so do those over every ring. -/
theorem exists_boundary_eq_of_int [PathConnectedSpace X] {R : Type} [CommRing R]
    (hH : ∀ z, (EdgeTwist.trivial X ℤ).boundary 0 z = 0 →
      ∃ w, (EdgeTwist.trivial X ℤ).boundary 1 w = z) {z : TwistedChains X R 1}
    (hz : (EdgeTwist.trivial X R).boundary 0 z = 0) :
    ∃ w, (EdgeTwist.trivial X R).boundary 1 w = z := by
  obtain ⟨x₁⟩ := PathConnectedSpace.nonempty (X := X)
  let P : (S : Type) → [CommRing S] → TwistedChains X S 0 →ₗ[S] TwistedChains X S 1 := fun S _ =>
    linearCombination S fun τ : SingularSimplex X 0 =>
      single (Hurewicz.pathSimplex (PathConnectedSpace.somePath x₁ (τ (simplexVertex 0)))) 1
  have hclosed : ∀ σ : SingularSimplex X 1, ∃ w, (EdgeTwist.trivial X ℤ).boundary 1 w =
      single σ 1 - P ℤ ((EdgeTwist.trivial X ℤ).boundary 0 (single σ 1)) := fun σ => by
    refine hH _ ?_
    rw [map_sub, EdgeTwist.boundary_single_ends,
      show ((EdgeTwist.trivial X ℤ).val σ : ℤ) = 1 from rfl, one_smul]
    simp only [P, map_sub, linearCombination_single, one_smul, trivial_boundary_pathSimplex,
      ContinuousMap.const_apply]
    abel
  choose w hw using hclosed
  let f := Int.castRingHom R
  have hP : ∀ c, mapCoeffs f 1 (P ℤ c) = P R (mapCoeffs f 0 c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single τ a => simp [P, mapCoeffs, linearCombination_single]
  have htriv := EdgeTwist.trivial_mapRing (X := X) f
  have hcomm : ∀ (k : ℕ) (c : TwistedChains X ℤ (k + 1)),
      (EdgeTwist.trivial X R).boundary k (mapCoeffs f (k + 1) c) =
        mapCoeffs f k ((EdgeTwist.trivial X ℤ).boundary k c) := fun k c => by
    rw [← htriv]; exact (boundary_mapCoeffs (EdgeTwist.trivial X ℤ) f k c).symm
  refine ⟨linearCombination R (fun σ => mapCoeffs f 2 (w σ)) z, ?_⟩
  have key : (EdgeTwist.trivial X R).boundary 1 ∘ₗ
      linearCombination R (fun σ => mapCoeffs f 2 (w σ)) =
        LinearMap.id - P R ∘ₗ (EdgeTwist.trivial X R).boundary 0 := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, LinearMap.id_apply,
      linearCombination_single, one_smul]
    rw [hcomm, hw, map_sub, hP, ← hcomm]
    simp [mapCoeffs]
  have h := LinearMap.congr_fun key z
  simpa [hz] using h

end Canon

end
