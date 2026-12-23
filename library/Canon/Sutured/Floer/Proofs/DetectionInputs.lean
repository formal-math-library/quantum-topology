/-
The detection theorems from the invariance under single moves and the two geometric inputs.
-/
import Canon.Bridge.Proofs.Sutured.Product.Endpoint
import Canon.Sutured.Floer.Proofs.LinkedPartnerGroups
import Canon.Sutured.Floer.Proofs.NotTaut.FingerDiagram
import Canon.Sutured.Floer.Proofs.NotTaut.FingerGroup
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Detection of tautness and of products from moves

Let single moves give partners of systems on each linked set of generators, in both directions.
Then a product has the integers, the group of its diagram without circles, and an irreducible
manifold that is not taut the trivial group, that of a diagram with fingers.  So sutured Floer
homology detects tautness once a taut manifold has a diagram with an isolated generator; and it
detects products once a taut manifold that is no product has a diagram with homology modulo two of
rank at least two.

## Main results

* `FarFloer.Sutured.hasGroup_int_of_isProduct`, `FarFloer.Sutured.hasGroup_zero_of_not_isTaut`:
  the groups of products and of manifolds that are not taut.
* `FarFloer.Sutured.natCard_homologyModTwo_of_equiv_int`: the integers give two classes modulo two.
* `FarFloer.Sutured.taut_detection_of_moves`: tautness.
* `FarFloer.Sutured.product_detection_of_moves`: products.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The homology of a product is the integers**, if single moves keep having that group. -/
theorem hasGroup_int_of_isProduct (hγ : γ.IsBalanced) [Nonempty M] (hp : γ.IsProduct)
    (hmoves : IsKeptByMoves (HasGroup (γ := γ) ℤ)) (D : BalancedDiagram γ)
    (hD : D.IsAdmissible) : HasGroup ℤ D := by
  obtain ⟨E, hsize, hE⟩ := SuturedManifold.IsProduct.exists_diagram_without_circles γ hp hγ
  exact hmoves.holds hE (fun T or => SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
    nonempty_homology_equiv_int_of_size_eq_zero hsize J or) hD

/-- **The homology of an irreducible manifold that is not taut vanishes**, if single moves keep
vanishing and diagrams with finger systems as found for such manifolds have none. -/
theorem hasGroup_zero_of_not_isTaut (hγ : γ.IsBalanced) (hM : Manifold3.IsIrreducible M)
    (hnt : ¬ γ.IsTaut) (hmoves : IsKeptByMoves (HasGroup (γ := γ) PUnit))
    (hfinger : ∀ (E : BalancedDiagram γ) [Nonempty E.Surface] (Pl Pu : Finset (Fin E.size))
      (F : FingerSystem E Pl Pu), E.IsAdmissible →
      (∀ C, AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
        pieceEnds E.lower F.source Pl Pu (F.piece C) ≤ 0) →
      (∀ x y f μ, E.IsClassDomain x y f μ → ∀ C,
        F.defect (x : E.SymProduct) C = F.defect (y : E.SymProduct) C) →
      (∀ x f μ, E.IsClassDomain x x f μ → ∀ m : Fin F.count → ℤ,
        (∀ p ∉ Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper,
          f p = ∑ C, m C * F.dom C p) →
        μ = ∑ C, m C * F.pieceIndex (x : E.SymProduct) C) →
      HasGroup PUnit E)
    (D : BalancedDiagram γ) (hD : D.IsAdmissible) : HasGroup PUnit D := by
  obtain ⟨E, _, Pl, Pu, F, hE, hχ, hdefect, hindex⟩ :=
    SuturedNotTaut.exists_fingerSystem_of_not_isTaut hγ hM hnt
  exact hmoves.holds hE (hfinger E Pl Pu F hE hχ hdefect hindex) hD

/-- **Integral homology the integers gives two classes modulo two.** -/
theorem natCard_homologyModTwo_of_equiv_int {D : BalancedDiagram γ} [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {J : T.Path} {or : T.Orientations}
    (h : (∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) ∧
      ∀ v, or.signedDifferential J.1 D.IsCounted univ
        (or.signedDifferential J.1 D.IsCounted univ v) = 0)
    (e : T.homology J or univ ≃+ ℤ) : Nat.card (D.homologyModTwo T J) = 2 := by
  obtain ⟨⟨f⟩, hd⟩ := nonempty_homology_univ_equiv_counts J or h.2
  set δ := Finsupp.linearCombination ℤ fun x : D.Generator =>
    ∑ᶠ y, Finsupp.single y (or.signedCount J.1 x y (D.IsCounted x y))
  have g : CyclesModBoundaries δ ≃+ ℤ := f.symm.trans e
  refine (natCard_cyclesModBoundaries_modTwo hd
    (mapRange_linearCombination_counts _ _ h.1)).trans ?_
  refine Eq.trans ?_
    (show (AddSubgroup.zmultiples (2 : ℤ)).index * 1 = 2 by simp [Int.index_zmultiples])
  congr 1
  · refine (AddSubgroup.index_map_equiv _ g).symm.trans ?_
    congr 1
    ext x
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, Int.mem_zmultiples_iff]
    refine ⟨?_, fun ⟨k, hk⟩ => ⟨2 • g.symm k, ⟨g.symm k, rfl⟩, by simp [hk]⟩⟩
    rintro ⟨-, ⟨y, rfl⟩, rfl⟩
    exact ⟨g y, by simp [two_mul, two_nsmul]⟩
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, smul_zero 2⟩, fun x => Subtype.ext (g.injective ?_)⟩
    have := congrArg g x.2
    rw [map_nsmul, map_zero, two_nsmul] at this
    rw [map_zero]
    omega

variable (hγ : γ.IsBalanced) (hM : Manifold3.IsIrreducible M)
  (hpath : HasPathIndependence γ) (hred : HasReductionModTwo γ) (hmove : HasMoveInvariance γ)

include hγ hM hpath hred hmove

/-- The homology of a manifold that is not taut vanishes on every diagram. -/
theorem hasGroup_punit_of_not_isTaut (hnt : ¬ γ.IsTaut) (D : BalancedDiagram γ)
    (hD : D.IsAdmissible) : HasGroup PUnit D :=
  hasGroup_zero_of_not_isTaut hγ hM hnt (hmove.isKeptByMoves_hasGroup hred (.inl inferInstance))
    (fun _ _ _ _ F hE hχ hdefect hindex =>
      FarFloer.SuturedNotTaut.hasGroup_punit_of_fingerSystem hpath hred F hE hχ hdefect hindex)
    D hD

/-- **Detection of tautness from the moves**, the diagram with an isolated generator of a taut
manifold. -/
theorem taut_detection_of_moves
    (hisolated : ∀ [Nonempty M], γ.IsTaut → ∃ (E : BalancedDiagram γ) (_ : Nonempty E.Surface)
      (x : E.Generator), E.IsAdmissible ∧ IsIsolatedGenerator E x) :
    (∃ (A : Type) (_ : AddCommGroup A), γ.IsSFH A) ∧
      ∀ (A : Type) [AddCommGroup A], γ.IsSFH A → (γ.IsTaut ↔ Nontrivial A) := by
  refine taut_detection_of_inputs hγ hM hpath (fun D _ hD T or ht => ?_)
    fun D _ hD T or hnt => ?_
  all_goals have : Nonempty M := ⟨D.inclusion (Classical.arbitrary _)⟩
  · obtain ⟨E, _, x, hE, hx⟩ := hisolated ht
    obtain ⟨G, hG, hEG⟩ := exists_hasGroupModTwo_nontrivial hE hx
    have hDG := (hmove.isKeptByMoves_hasGroupModTwo hγ hred G).holds hE @hEG hD
    exact ((hred D hD T or).and (hDG T)).mono fun J ⟨hJ, ⟨e⟩⟩ =>
      ⟨hJ.1, hJ.2, e.toEquiv.nontrivial⟩
  · have := hasGroup_punit_of_not_isTaut hγ hM hpath hred hmove hnt D hD
    exact (this T or).mono fun J ⟨e⟩ => e.toEquiv.subsingleton

/-- **Detection of products from the moves**, a diagram with homology modulo two of rank at least
two for a taut manifold that is no product. -/
theorem product_detection_of_moves
    (hbig : ∀ [Nonempty M], γ.IsTaut → ¬ γ.IsProduct →
      ∃ (E : BalancedDiagram γ) (_ : Nonempty E.Surface) (G : ModuleCat.{0} (ZMod 2)),
        E.IsAdmissible ∧ 2 ≤ Module.finrank (ZMod 2) G ∧ HasGroupModTwo G E) :
    (∃ (A : Type) (_ : AddCommGroup A), γ.IsSFH A) ∧
      ∀ (A : Type) [AddCommGroup A], γ.IsSFH A → (Nonempty (A ≃+ ℤ) ↔ γ.IsProduct) := by
  refine product_detection_of_inputs hγ hM hpath (fun D _ hD T or hp => ?_)
    fun D _ hD T or => ?_
  all_goals have : Nonempty M := ⟨D.inclusion (Classical.arbitrary _)⟩
  · exact hasGroup_int_of_isProduct hγ hp
      (hmove.isKeptByMoves_hasGroup hred (.inr ⟨AddEquiv.refl ℤ⟩)) D hD T or
  by_cases hp : γ.IsProduct
  · exact SurfaceFloerData.holdsForGenericPath_of_forall fun _ _ => hp
  by_cases ht : γ.IsTaut
  · obtain ⟨E, _, G, hE, hG, hEG⟩ := hbig ht hp
    have hDG := (hmove.isKeptByMoves_hasGroupModTwo hγ hred G).holds hE @hEG hD
    refine ((hred D hD T or).and (hDG T)).mono fun J ⟨hJ, ⟨g⟩⟩ ⟨e⟩ => ?_
    have h2 := natCard_homologyModTwo_of_equiv_int hJ e
    have : Finite (D.homologyModTwo T J) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
    have hfin : Module.Finite (ZMod 2) (D.homologyModTwo T J) := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, g.finrank_eq] at h2
    have := Nat.pow_right_injective le_rfl (h2.trans (pow_one 2).symm)
    omega
  · have := hasGroup_punit_of_not_isTaut hγ hM hpath hred hmove ht D hD
    refine (this T or).mono fun J ⟨z⟩ ⟨e⟩ => ?_
    exact absurd (e.symm.trans z).injective fun h => zero_ne_one (h (Subsingleton.elim _ _))

end FarFloer.Sutured

end
