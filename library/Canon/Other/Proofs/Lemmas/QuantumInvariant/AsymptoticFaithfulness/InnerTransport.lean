import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.Global
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Inner classes on all closed surfaces from those on the standard ones

A diffeomorphism of a closed surface acting by the identity at a point is carried to one of the
standard surface, so it is isotopic to the identity as soon as that is so there.

## Main results

* `Canon.QuantumRep.innerActsTrivially_of_standardSurface`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

open HandlebodyProfile FundamentalGroup

/-- Conjugation by a diffeomorphism keeps smooth isotopy to the identity. -/
theorem isSmoothlyIsotopicToId_conj_diffeomorph {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] (e : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N) {f : N → N}
    (hf : IsSmoothlyIsotopicToId (𝓡 2) ∅ f) {f' : M → M} (h : ∀ y, f' y = e.symm (f (e y))) :
    IsSmoothlyIsotopicToId (𝓡 2) ∅ f' := by
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := hf
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun q : ℝ × M => (q.1, e q.2) := contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)
  exact ⟨fun q => e.symm (F (q.1, e q.2)), fun q => e.symm (G (q.1, e q.2)),
    e.symm.contMDiff.comp (hF.comp hp), e.symm.contMDiff.comp (hG.comp hp),
    fun t y => by simp [hGF], fun t y => by simp [hFG], fun _ p hp => absurd hp
      (Set.notMem_empty p),
    fun y => by simp [h0], fun y => by simp [h1, h]⟩

/-- The endomorphisms along a path of a map and of the map carried by another correspond. -/
theorem equivOfPath_map_carried {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (E : C(M, N)) (φ : C(M, M)) (f : C(N, N)) (hc : ∀ y, f (E y) = E (φ y)) {x : M}
    (p : Path (φ x) x) (b : FundamentalGroup M x) :
    fundamentalGroupMulEquivOfPath ((p.map E.continuous).cast (hc x) rfl)
      (FundamentalGroup.map f (E x) (FundamentalGroup.map E x b)) =
        FundamentalGroup.map E x
          (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ x b)) := by
  have key : ∀ F₁ F₂ : C(M, N), F₁ = F₂ → ∀ (z : N) (q : Path (F₂ x) z) (hx : F₁ x = F₂ x),
      fundamentalGroupMulEquivOfPath (q.cast hx rfl) (FundamentalGroup.map F₁ x b) =
        fundamentalGroupMulEquivOfPath q (FundamentalGroup.map F₂ x b) := by
    rintro F₁ _ rfl z q hx
    rfl
  rw [map_equivOfPath, ← fundamentalGroup_map_comp, ← fundamentalGroup_map_comp]
  exact key (f.comp E) (E.comp φ) (ContinuousMap.ext hc) _ _ _

/-- Inner classes are trivial on every closed surface once they are on the standard surfaces. -/
theorem innerActsTrivially_of_standardSurface
    (hB : ∀ {g : ℕ}, 1 ≤ g → ∀ f : Surface g ≃ₜ Surface g,
      f ∈ diffeomorphismGroup (𝓡 2) (Surface g) → ∀ {x : Surface g} (p : Path (f x) x),
        (∀ a, fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map (⟨f, f.continuous⟩ : C(Surface g, Surface g)) x a) = a) →
          IsSmoothlyIsotopicToId (𝓡 2) ∅ f)
    (S : ClosedOrientedManifold 2) : InnerActsTrivially S := by
  intro g h1 hg φ x p hp
  obtain ⟨e, -⟩ : ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g,
      IsOrientationPreserving S.orientation (StandardCollar.orientation g) e :=
    StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hg
  let f : Surface g ≃ₜ Surface g :=
    (e.symm.toHomeomorph.trans (φ : S.carrier ≃ₜ S.carrier)).trans e.toHomeomorph
  have hf : f ∈ diffeomorphismGroup (𝓡 2) (Surface g) :=
    ⟨e.contMDiff.comp (φ.2.1.1.comp e.symm.contMDiff),
      e.contMDiff.comp (φ.2.1.2.comp e.symm.contMDiff)⟩
  let E : C(S.carrier, Surface g) := ⟨e, e.continuous⟩
  let E' : C(Surface g, S.carrier) := ⟨e.symm, e.symm.continuous⟩
  have hc : ∀ y, f (E y) = E (markedMap φ y) := fun y =>
    congrArg (fun z => e ((φ : S.carrier ≃ₜ S.carrier) z)) (e.symm_apply_apply y)
  have key := hB h1 f hf ((p.map E.continuous).cast (hc x) rfl) fun a => by
    obtain ⟨b, rfl⟩ : ∃ b, FundamentalGroup.map E x b = a := by
      refine ⟨FundamentalGroup.mapOfEq E' (e.symm_apply_apply x) a, ?_⟩
      have := (mapOfEq_comp E E' (e.symm_apply_apply x) (rfl : E x = E x)
        (e.apply_symm_apply (e x)) a).trans (mapOfEq_congr (g := ContinuousMap.id (Surface g))
          (ContinuousMap.ext e.apply_symm_apply) _ rfl a)
      exact ((mapOfEq_apply E (rfl : E x = E x) _).trans
        (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm.trans (this.trans
          ((mapOfEq_apply _ _ _).trans ((Path.Homotopic.Quotient.cast_rfl_rfl _).trans
            (fundamentalGroup_map_id a))))
    exact (equivOfPath_map_carried E (markedMap φ) ⟨f, f.continuous⟩ hc p b).trans
      (congrArg _ (hp b))
  rw [MappingClassGroup.mk_eq_one_iff]
  exact isSmoothlyIsotopicToId_conj_diffeomorph e key fun y => by simp [f]

end Canon.QuantumRep
