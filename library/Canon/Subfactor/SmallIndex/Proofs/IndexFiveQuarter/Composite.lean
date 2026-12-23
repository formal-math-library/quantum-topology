import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeDims
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeGraphs
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeWords
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeCase
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeClass

/-!
# The composites at `3 + √5`

A lattice with a composite realisation is realised, up to duality, by a free composition, or has
the box dimensions of a composite with a first coincidence of words at most three. These fix the
graphs: those of the tensor product, or one of the closed states left above a single invertible
vertex by the searches for a coincidence at two and at three.

## Main results

* `FarTopology.Subfactor.exists_realisations`: realisations of a lattice and of its dual.
* `FarTopology.Subfactor.composite_class`: the classes of the composites.
-/

open LambdaLattice SmallIndexSubfactors Module
open VonNeumannAlgebra (jonesIndex)
open scoped ENNReal goldenRatio

universe u

namespace FarTopology.Subfactor

open _root_.Subfactor _root_.Subfactor.Gap

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- When a lattice or its dual is realised on a space, both are realised on it. -/
theorem exists_realisations {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {N M : VonNeumannAlgebra K}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice ∨
      IsStandardInvariant N M L.dual.toCommutingSquareLattice) :
    (∃ P Q : VonNeumannAlgebra K, IsStandardInvariant P Q L.toCommutingSquareLattice) ∧
      ∃ P Q : VonNeumannAlgebra K, IsStandardInvariant P Q L.dual.toCommutingSquareLattice := by
  have key : ∀ {𝔅 : Type} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
      {L' : LambdaLattice 𝔅}, IsStandardInvariant N M L'.toCommutingSquareLattice →
      ∃ Q : VonNeumannAlgebra K, IsStandardInvariant M Q L'.dual.toCommutingSquareLattice := by
    intro 𝔅 _ _ _ _ L' h'
    obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_of_standardInvariant h'
    obtain ⟨M₁, e, tr, -, -, -, -, -, hd⟩ :=
      exists_haveDualStandardInvariants_basicConstruction hN hM hNM hfin
    exact ⟨M₁, isStandardInvariant_dual_of_haveDual h' hd⟩
  rcases h with h | h
  · obtain ⟨Q, hQ⟩ := key h
    exact ⟨⟨N, M, h⟩, M, Q, hQ⟩
  · obtain ⟨Q, hQ⟩ := key h
    exact ⟨⟨M, Q, StandardInvariantSanity.of_isomorphic hQ
      (isomorphic_toCommutingSquareLattice_iff.2 (isomorphic_dual_dual L).symm)⟩, N, M, h⟩

/-- **The composites.** Let the tests `p` and `q` be passed by the closed states left by the
searches for a coincidence at two and at three. A lattice at `3 + √5` with a single invertible
vertex at depth two in it or its dual and a composite realisation is realised, up to duality, by a
free composition, has the graphs of the tensor product, or passes `p` or `q`, up to duality. -/
theorem composite_class (p q : List Enumeration.LevelUnits → Bool)
    (hp : compositeFinalTwo.all p = true) (hq : compositeFinalThree.all q = true)
    (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥) (hx : L.modulus ^ 2 = 3 + √5)
    (hsi : HasSingleInvertible L ∨ HasSingleInvertible L.dual)
    (h : HasCompositeRealisation.{u} L) :
    IsFreeRealised.{u} L ∨ IsFreeRealised.{u} L.dual ∨ HasLeaf tensorLeaf L ∨
      HasLeaf p L ∨ HasLeaf p L.dual ∨ HasLeaf q L ∨ HasLeaf q L.dual := by
  obtain ⟨K, _, _, _, N, P, M, hN, hP, hM, hNP, hPM, hirr, hor, hPN, hMP⟩ :=
    h.exists_irreducible h01
  obtain ⟨I, W, halt, hbox⟩ :=
    exists_wordData_finrank_alg hN hP hM hNP hPM hirr hPN hMP
  rcases halt with hfree | ⟨k, hk3, hk, heq⟩
  · rcases hor with hL | hL
    · obtain ⟨K', _, _, _, N', M', hF, hD⟩ := exists_isFreeComposition_dual_of_noCoincidence
        hN hP hM hNP hPM hirr hPN hMP hL W hfree (hbox _ hL)
      exact Or.inr (Or.inl ⟨K', _, _, _, N', M', hF, hD⟩)
    · obtain ⟨K', _, _, _, N', M', hF, hD⟩ :=
        exists_isFreeComposition_dual_of_noCoincidence (L := L.dual)
          hN hP hM hNP hPM hirr hPN hMP hL W hfree
          (fun n => hbox L.dual.toCommutingSquareLattice hL n)
      exact Or.inl ⟨K', _, _, _, N', M', hF, StandardInvariantSanity.of_isomorphic hD
        (isomorphic_toCommutingSquareLattice_iff.2 (isomorphic_dual_dual L).symm)⟩
  · have : Finite I := finite_of_coincidence W hk heq
    have hmem : (List.range 13).map (fun n => finrank ℂ (L.alg 0 n)) ∈ compositeDims := by
      rcases hor with hL | hL
      · exact dims_mem_compositeDims W (Or.inl fun _ => rfl) (hbox _ hL) hk3 hk heq
      · exact dims_mem_compositeDims W (L' := fun n => finrank ℂ (L.dual.alg 0 n))
          (Or.inr fun _ => rfl) (fun n => hbox L.dual.toCommutingSquareLattice hL n) hk3 hk heq
    obtain ⟨⟨P₀, Q₀, hL⟩, P₁, Q₁, hD⟩ := exists_realisations hor
    have hst' := L.dual_isStandard hst
    have h01' := alg_zero_one_dual_eq_bot h01
    have hx' : L.dual.modulus ^ 2 = 3 + √5 := by rw [L.dual_modulus, hx]
    simp only [compositeDims, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hd | hd | hd
    · obtain ⟨lv, lv', t, ht, htl⟩ :=
        exists_tensorLeaf_of_dimsOne hst hL h01 hx hd
      exact Or.inr (Or.inr (Or.inl ⟨hst, lv, lv', t, ht, htl⟩))
    · rcases hsi with hsi | hsi
      · obtain ⟨lv, lv', t, ht, htm⟩ :=
          exists_truncation_of_dimsTwo hst hL h01 hx hsi hd
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hst, lv, lv', t, ht, List.all_eq_true.1 hp t htm⟩)))
      · obtain ⟨lv, lv', t, ht, htm⟩ := exists_truncation_of_dimsTwo hst' hD h01' hx' hsi
          ((List.map_congr_left fun n _ => finrank_dual_alg_zero L n).trans hd)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hst', lv, lv', t, ht, List.all_eq_true.1 hp t htm⟩))))
    · rcases hsi with hsi | hsi
      · obtain ⟨lv, lv', t, ht, htm⟩ :=
          exists_truncation_of_dimsThree hst hL h01 hx hsi hd
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hst, lv, lv', t, ht, List.all_eq_true.1 hq t htm⟩)))))
      · obtain ⟨lv, lv', t, ht, htm⟩ := exists_truncation_of_dimsThree hst' hD h01' hx' hsi
          ((List.map_congr_left fun n _ => finrank_dual_alg_zero L n).trans hd)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hst', lv, lv', t, ht, List.all_eq_true.1 hq t htm⟩)))))

end FarTopology.Subfactor
