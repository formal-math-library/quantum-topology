import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.Transport
import Canon.Other.Proofs.Lemmas.Subfactor.AmenableExtremal

/-!
# Standard invariants of conjugate subfactors

An isomorphism of II₁ factors preserves the trace, so the Jones towers of conjugate subfactors are
isomorphic level by level and a standard invariant of one subfactor is one of the other. As an
amenable subfactor has a standard invariant, conjugate amenable subfactors have a common one.

## Main results

* `Canon.Subfactor.AreConjugate.isStandardInvariant`
* `Canon.Subfactor.AreConjugate.exists_common_isStandardInvariant`
-/

noncomputable section

open scoped ComplexOrder

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q] [IIOneFactor Q]
  {P : Subfactor Q}

/-- A standard invariant of a subfactor is one of every conjugate subfactor. -/
theorem AreConjugate.isStandardInvariant (h : N.AreConjugate P) {L : StandardLambdaLattice}
    (hL : N.IsStandardInvariant L) : P.IsStandardInvariant L := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨T, hind, g, hg, himg, hproj, htrg⟩ := hL
  have htr : ∀ x, tr (θ x) = tr x := fun x => by
    have h := eq_tr_of_tracial ((tr (M := Q)).comp θ.toStarAlgHom.toAlgHom.toLinearMap)
      (fun a => by
        show 0 ≤ tr (θ (star a * a))
        rw [map_mul, map_star]
        exact tr_star_mul_self_nonneg _)
      (by simp [tr_one]) (fun a b => by
        show tr (θ (a * b)) = tr (θ (b * a))
        rw [map_mul θ, map_mul θ, tr_mul_comm])
    exact LinearMap.congr_fun h x
  obtain rfl : N.map θ htr = P := by
    refine SetLike.ext' ?_
    rw [← hθ]
    rfl
  obtain ⟨T'⟩ := nonempty_jonesTower (N.map θ htr) (by
    rw [HasFiniteIndex, index_map]
    exact T.hasFiniteIndex)
  obtain ⟨Φ, hΦ, hΦtr, he⟩ := JonesTower.exists_compatibleEquiv_map θ htr T T'
  choose η hη using fun (m n : ℕ) (h : m ≤ n) =>
    JonesTower.exists_commutantEquiv_of_compatible hΦ h
  refine ⟨T', by rw [index_map]; exact hind,
    fun j => (Φ j : T.obj j →⋆ₐ[ℂ] T'.obj j).comp (g j), fun j x => ?_, fun i j hij => ?_,
    fun n => ?_, fun j x => (hΦtr j _).trans (htrg j x)⟩
  · show Φ (j + 1) (g (j + 1) (L.rowInclusion j x)) = T'.incl j (Φ j (g j x))
    rw [hg, hΦ]
  · refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hgx : g j x ∈ T.higherRelativeCommutant hij := by
        rw [← SetLike.mem_coe, ← himg i j hij]
        exact ⟨x, hx, rfl⟩
      show Φ j (g j x) ∈ T'.higherRelativeCommutant hij
      rw [← hη i j hij ⟨_, hgx⟩]
      exact (η i j hij ⟨_, hgx⟩).2
    · obtain ⟨x, hx⟩ := EquivLike.surjective (η i j hij) ⟨y, hy⟩
      obtain ⟨z, hz, hzx⟩ : (x : T.obj j) ∈ g j '' {z | (z : L.Alg) ∈ L.alg i j} := by
        rw [himg i j hij]
        exact x.2
      refine ⟨z, hz, ?_⟩
      show Φ j (g j z) = y
      rw [hzx, ← hη i j hij x, hx]
  · exact (congrArg (Φ (n + 2)) (hproj n)).trans (he n)

/-- Conjugate subfactors, one of them amenable, have a common standard invariant: the direct
implication in the classification by standard invariants. -/
theorem AreConjugate.exists_common_isStandardInvariant (h : N.AreConjugate P)
    (hN : N.IsAmenable) :
    ∃ L L' : StandardLambdaLattice,
      N.IsStandardInvariant L ∧ P.IsStandardInvariant L' ∧ L.IsIsomorphic L' := by
  obtain ⟨L, hL⟩ := hN.exists_isStandardInvariant
  exact ⟨L, L, hL, h.isStandardInvariant hL, StarAlgEquiv.refl ℂ _, fun i j => Set.image_id _,
    fun n => rfl, fun x => rfl⟩

end Canon.Subfactor

end
