import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Torelli
import Canon.Other.Proofs.Lemmas.Manifold.Surface.InvolutionHomology
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Global
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HalfTurn

/-!
# The hyperelliptic class of genus two

A hyperelliptic involution negates first homology, so on the fundamental group of a surface of
genus two its square is inner and it negates every homomorphism to the integers modulo three.
Hence it fixes every character, and it is not inner, so its class is not trivial.

## Main results

* `Canon.QuantumRep.abelianization_of_apply_eq_inv`
* `Canon.QuantumRep.exists_and_forall_isHyperellipticInvolution_two`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

open CharacterVariety.CharacterRigidity

variable {S : ClosedOrientedManifold 2}

/-- An endomorphism induced by a hyperelliptic involution inverts the classes of the abelianised
fundamental group. -/
theorem abelianization_of_apply_eq_inv {g : ℕ}
    {φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hφ : IsHyperellipticDiffeomorphism g φ) {x : S.carrier}
    {θ : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (h : IsLoopInducedBy (markedMap φ) θ) (a : FundamentalGroup S.carrier x) :
    Abelianization.of (θ a) = (Abelianization.of a)⁻¹ := by
  obtain ⟨hg, hsq, hfix⟩ := hφ
  have := hg.connectedSpace
  obtain ⟨p, hp⟩ := h
  have hinv : Function.Involutive (markedMap φ) := fun y =>
    DFunLike.congr_fun (congrArg (fun ψ : markedDiffeomorphismGroup S.orientation
      (∅ : Set S.carrier) => (ψ : S.carrier ≃ₜ S.carrier)) hsq) y
  have hclass : toReducedHomology x (abelianizedClass (θ a)) =
      toReducedHomology x (abelianizedClass a⁻¹) := by
    rw [hp, ← AbelianizedFundamentalGroup.conj_homologyClass, toReducedHomology_conj]
    show toReducedHomology ((markedMap φ) x)
      (AbelianizedFundamentalGroup.map (markedMap φ) x (abelianizedClass a)) = _
    rw [← reducedMap_toReducedHomology, reducedMap_eq_neg_of_involutive hg φ.2.1.1 hinv hfix,
      ← map_neg]
    rfl
  exact (bijective_toReducedHomology x).1 hclass

/-- In genus two there is a hyperelliptic class, and every one fixes the characters and is not
trivial. -/
theorem exists_and_forall_isHyperellipticInvolution_two (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] (hg : IsSurfaceOfType 2 0 S.carrier) :
    (∃ ι : MappingClassGroup S.orientation (∅ : Set S.carrier),
      MappingClassGroup.IsHyperellipticInvolution 2 ι) ∧
    ∀ ι : MappingClassGroup S.orientation (∅ : Set S.carrier),
      MappingClassGroup.IsHyperellipticInvolution 2 ι → IsCharacterFixing ι ∧ ι ≠ 1 := by
  refine ⟨StandardSurface.exists_isHyperellipticInvolution S hg, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨x⟩ : Nonempty S.carrier := ConnectedSpace.toNonempty
  obtain ⟨θ, hθ⟩ := exists_isLoopInducedBy φ x
  have h1 : ContinuousMap.id S.carrier =
      markedMap (1 : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) := rfl
  obtain ⟨v, hv⟩ := (isLoopInducedBy_id.of_homotopic
    (f := (markedMap φ).comp (markedMap φ)) (by
      rw [h1]
      exact homotopic_of_mk_eq (φ := φ * φ) (by rw [hφ.2.1]))).exists_conj (hθ.comp hθ)
  obtain ⟨e⟩ := nonempty_mulEquiv_surfaceGroup hg x
  set θ' := (e.toMonoidHom.comp θ).comp e.symm.toMonoidHom
  obtain ⟨hfix, hout⟩ := fixesCharacters_of_negates (θ := θ') (v := e v)
    (fun y => e.symm.injective (by simpa [θ'] using hv (e.symm y))) fun f y => by
    obtain ⟨F, hF⟩ : ∃ F : Abelianization (FundamentalGroup S.carrier x) →*
        Multiplicative (ZMod 3), ∀ a, F (Abelianization.of a) = f (e a) :=
      ⟨Abelianization.lift (f.comp e.toMonoidHom), fun a => Abelianization.lift_apply_of _ a⟩
    have := hF (θ (e.symm y))
    rw [abelianization_of_apply_eq_inv hφ hθ, map_inv, hF, e.apply_symm_apply] at this
    simpa [θ'] using this.symm
  have hθfix : FixesCharacters θ := fun σ a => by simpa [θ'] using hfix.congr e σ a
  refine ⟨isCharacterFixing_of_isLoopInducedBy hθ hθfix, fun hone => hout ?_⟩
  obtain ⟨u, hu⟩ := ((isLoopInducedBy_id (x := x)).of_homotopic (f := markedMap φ) (by
    rw [h1]
    exact homotopic_of_mk_eq (by rw [hone, map_one]))).exists_conj hθ
  exact ⟨e u, fun y => e.symm.injective (by simpa [θ'] using hu (e.symm y))⟩

end Canon.QuantumRep
