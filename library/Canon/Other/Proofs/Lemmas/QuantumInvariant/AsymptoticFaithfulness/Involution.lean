import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SurfaceGroupReduced
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Fixing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.OuterAction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Thickening
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FreeAlgebra
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.MovedClass
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Detection
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Basic

/-!
# Classes of order two fixing the characters act trivially

A map of a surface that fixes the classical skein algebra, at `A = -1`, and is an involution of
the generic one fixes the skein algebra at every parameter: on the generic algebra the difference
`d` from the identity satisfies `d² = -2d` and takes values divisible by `T + 1`, hence by every
power of it. A map of a closed surface that fixes the characters of the fundamental group fixes
the classical skein algebra. So a mapping class of order at most two that fixes the characters,
such as the hyperelliptic involution, is in the kernel of every quantum representation.

## Main results

* `Canon.SkeinAlgebra.map_eq_self_of_involutive`;
* `Canon.QuantumRep.quantumRepresentation_eq_one_of_fixesCharacters`.
-/

noncomputable section

open Module Function
open scoped Manifold ContDiff LaurentPolynomial MatrixGroups

namespace Canon

open CharacterVariety.CharacterRigidity

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [ChartedSpace H F]
  [IsManifold I ∞ F] {o : ManifoldOrientation I F} {f : F → F}

/-- An involution of the generic skein algebra that fixes the algebra at `A = -1` is the
identity. -/
theorem map_generic_eq_self_of_involutive (hE : finrank ℝ E = 2) (hf : ContMDiff I I ∞ f)
    (hinj : Injective f) (ho : IsOrientationPreserving o o f)
    (hinv : ∀ z, inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho
      (inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho z) = z)
    (h : ∀ x, inducedMap ℂ (-1 : ℂˣ) hf hinj ho x = x)
    (x : SkeinAlgebra o ℂ[T;T⁻¹] genericParameter) :
    inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho x = x := by
  have := free o ℂ[T;T⁻¹] genericParameter hE
  let u : ℂ[T;T⁻¹] := LaurentPolynomial.T 1 - LaurentPolynomial.C ((-1 : ℂˣ) : ℂ)
  let d : SkeinAlgebra o ℂ[T;T⁻¹] genericParameter →ₗ[ℂ[T;T⁻¹]]
      SkeinAlgebra o ℂ[T;T⁻¹] genericParameter :=
    (inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho).toLinearMap - LinearMap.id
  have hd : ∀ z, d z = inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho z - z := fun _ => rfl
  have h1 : ∀ z, ∃ y, d z = u • y := fun z => exists_eq_smul_of_specialize_eq_zero _ (by
    rw [hd, map_sub, specialize_map, h, sub_self])
  have hdd : ∀ z, d (d z) = -(2 : ℂ[T;T⁻¹]) • d z := fun z => by
    rw [hd (d z), hd z, map_sub, hinv]
    module
  have h2 : LaurentPolynomial.C (2⁻¹ : ℂ) * (2 : ℂ[T;T⁻¹]) = 1 := by
    rw [show (2 : ℂ[T;T⁻¹]) = LaurentPolynomial.C 2 from (map_ofNat LaurentPolynomial.C 2).symm,
      ← map_mul]
    norm_num
  have hk : ∀ (k : ℕ) z, ∃ y, d z = u ^ k • y := by
    intro k
    induction k with
    | zero => exact fun z => ⟨d z, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      intro z
      obtain ⟨y, hy⟩ := ih z
      obtain ⟨y', hy'⟩ := h1 y
      refine ⟨-LaurentPolynomial.C (2⁻¹ : ℂ) • y', ?_⟩
      have he : d z = -LaurentPolynomial.C (2⁻¹ : ℂ) • d (d z) := by
        rw [hdd, smul_smul, neg_mul_neg, h2, one_smul]
      rw [he, hy, map_smul, hy', smul_smul (u ^ k) u y', ← pow_succ, smul_comm]
  refine sub_eq_zero.1 (by_contra fun hne => ?_)
  obtain ⟨j, y, hy, hy0⟩ := exists_eq_pow_smul_specialize_ne_zero (-1 : ℂˣ) hne
  obtain ⟨z, hz⟩ := hk (j + 1) x
  have hu : u ^ j ≠ 0 := pow_ne_zero j fun h0 => by
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (1 : ℂˣ)) h0
    norm_num [u] at this
  have hyz : y = u • z := smul_right_injective _ hu <| by
    show u ^ j • y = u ^ j • u • z
    rw [← mul_smul, ← pow_succ, ← hz]
    exact hy.symm
  refine hy0 ?_
  rw [hyz, map_smulₛₗ]
  simp [u]

/-- An involution of the generic skein algebra that fixes the algebra at `A = -1` fixes it over
every complex algebra at every parameter. -/
theorem map_eq_self_of_involutive (hE : finrank ℝ E = 2) (hf : ContMDiff I I ∞ f)
    (hinj : Injective f) (ho : IsOrientationPreserving o o f)
    (hinv : ∀ z, inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho
      (inducedMap ℂ[T;T⁻¹] genericParameter hf hinj ho z) = z)
    (h : ∀ x, inducedMap ℂ (-1 : ℂˣ) hf hinj ho x = x) {S : Type*} [CommRing S] (g : ℂ →+* S) (a : Sˣ)
    (x : SkeinAlgebra o S a) : inducedMap S a hf hinj ho x = x := by
  induction x using induction_on with
  | h0 => simp
  | hadd u v hu hv => rw [map_add, hu, hv]
  | hmk r L =>
    rw [map_smul, ← specialize_mk g a L, ← specialize_map,
      map_generic_eq_self_of_involutive hE hf hinj ho hinv h]

/-- A map of a connected closed oriented surface that fixes the characters of the fundamental
group fixes the skein algebra at `A = -1`. -/
theorem map_eq_self_of_fixesCharacters (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
    {f : S.carrier → S.carrier} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving S.orientation S.orientation f) {x : S.carrier}
    (p : Path (f x) x)
    (h : FixesCharacters ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map ⟨f, hf.continuous⟩ x)))
    (u : SkeinAlgebra S.orientation ℂ (-1)) :
    inducedMap ℂ (-1) hf hinj ho u = u := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : LocallyPathConnectedSpace S.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := CharacterVariety.Relator.isReduced_characterRing_of_surfaceGroup
    (SurfaceCells.isFreeGroup_or_surfaceGroup (𝓡 2) hE x)
  have htr : ∀ (ρ : FundamentalGroup S.carrier x →* SL(2, ℂ)) v,
      Skein.traceHom ρ S.orientation (inducedMap ℂ (-1) hf hinj ho v) =
        Skein.traceHom ρ S.orientation v := by
    intro ρ v
    induction v using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      have hg : ∀ i, ∃ γ : FundamentalGroup S.carrier x,
          LoopRepresents (fun t => (L.curve i t).1) γ := fun i =>
        Skein.exists_loopRepresents
          ((Skein.thickeningProjection S.carrier).comp (Skein.curveMap L i))
          ((Skein.isCircuit_curveMap L i).periodic.comp Prod.fst) x
      choose γ hγ using hg
      have hγ' : ∀ i, LoopRepresents
          (fun t => ((L.map (Skein.contMDiff_thicken hf) (hinj.prodMap injective_id)
            (Skein.isOrientationPreserving_thicken hf ho).injective_mfderiv).curve i t).1)
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
            (FundamentalGroup.map ⟨f, hf.continuous⟩ x) (γ i)) := fun i => by
        have h' := (Skein.TwicePuncturedDisc.loopRepresents_map ⟨f, hf.continuous⟩ rfl
          (hγ i)).mulEquivOfPath p
        rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h'
        exact h'
      rw [map_smul, map_smul, map_smul, inducedMap_mk, Skein.traceHom_mk ρ _ _ _ hγ',
        Skein.traceHom_mk ρ _ L γ hγ]
      exact congrArg (r • ·) (Finset.prod_congr rfl fun i _ => congrArg Neg.neg (h ρ (γ i)))
  by_contra hne
  obtain ⟨ρ, hρ⟩ := exists_traceHom_ne_zero hE S.orientation x (sub_ne_zero.2 hne)
  exact hρ (by rw [map_sub, htr, sub_self])

end SkeinAlgebra

namespace QuantumRep

/-- A mapping class of a connected closed oriented surface with trivial square that fixes the
characters of the fundamental group acts trivially in every quantum representation. -/
theorem quantumRepresentation_eq_one_of_fixesCharacters (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier]
    (φ : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    (hsq : MappingClassGroup.mk S.orientation ∅ φ * MappingClassGroup.mk S.orientation ∅ φ = 1)
    {x : S.carrier} {θ : FundamentalGroup S.carrier x →* FundamentalGroup S.carrier x}
    (hθ : IsLoopInducedBy ⟨_, φ.2.1.1.continuous⟩ θ) (h : FixesCharacters θ) (a : ℂˣ) :
    quantumRepresentation S.orientation ℂ a (MappingClassGroup.mk S.orientation ∅ φ) = 1 := by
  obtain ⟨p, hp⟩ := hθ
  obtain rfl : θ = (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map ⟨_, φ.2.1.1.continuous⟩ x) := MonoidHom.ext hp
  rw [← map_mul] at hsq
  have hiso : φ * φ ∈ isotopicToIdSubgroup S.orientation (∅ : Set S.carrier) :=
    (QuotientGroup.eq_one_iff _).1 hsq
  have hinv : ∀ z, SkeinAlgebra.inducedMap ℂ[T;T⁻¹] SkeinAlgebra.genericParameter φ.2.1.1
      (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1
      (SkeinAlgebra.inducedMap ℂ[T;T⁻¹] SkeinAlgebra.genericParameter φ.2.1.1
        (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 z) = z := fun z =>
    (SkeinAlgebra.map_comp_apply φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 φ.2.1.1
      (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 z).symm.trans
      (SkeinAlgebra.map_apply_of_isSmoothlyIsotopicToId _ _ _ hiso z)
  refine AlgEquiv.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quantumRepresentation_mk_apply, SkeinAlgebra.map_eq_self_of_involutive
    finrank_euclideanSpace_fin φ.2.1.1 (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 hinv
    (SkeinAlgebra.map_eq_self_of_fixesCharacters S φ.2.1.1
      (φ : S.carrier ≃ₜ S.carrier).injective φ.2.2.1 p h) (RingHom.id ℂ) a]
  rfl

end QuantumRep

end Canon
