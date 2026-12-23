/-
The ordered tetrahedra of a gluing as the simplices of a cusped cycle.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellHat
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellIntegral
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeBalls

/-!
# The cells of an ordered gluing in the completed space

Let the group of a complete structure of finite volume be the group of a matched gluing of ideal
tetrahedra with an order of the vertices that the pairings keep.  The ordered tetrahedra are
simplices of the space completed at the parabolic fixed points: their vertices are different ideal
points, they are smooth elsewhere, glued faces differ by an element of the group with opposite
signs, and their signed sum integrates every invariant density that vanishes on the horoballs.

## Main results

* `VolumeConjecture.Expansion.integrableOn_hyperbolicDensity_of_ball`
* `VolumeConjecture.Expansion.exists_cellFamily`
-/

noncomputable section

open Matrix Set MeasureTheory CuspChains DecoratedSimplex
open scoped MatrixGroups OnePoint

namespace VolumeConjecture.Expansion

open Canon.IdealTetrahedron
open Hyperbolic (CompleteStructure otherGroup)
open Hyperbolic.UpperHalfSpace (coords)
open Hyperbolic.CompleteStructure (cuspAction)

/-- Vectors with independent null forms lie on different lines. -/
theorem injective_vectorPoint {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) :
    Function.Injective fun k => vectorPoint (v k) := fun i j hij =>
  by_contra fun hne => vecDet_ne_zero hv hne
    ((vectorPoint_eq_iff (ne_zero_of_isIndependent hv i) (ne_zero_of_isIndependent hv j)).1 hij)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- An invariant continuous density that vanishes on the horoballs is integrable over every
fundamental domain. -/
theorem integrableOn_hyperbolicDensity_of_ball (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) {T : ℝ} (hT : 2 ≤ T) {f : ℂ × ℝ → ℂ}
    (hf : ContinuousOn f {y | 0 < y.2})
    (hzero : letI := cuspAction hΓ; ∀ q, ∀ x ∈ (gaugeBalls hΓ h hT).ball q, f (coords x) = 0)
    (hinv : ∀ γ ∈ S.Γ, ∀ x, hyperbolicDensity f (γ x) = hyperbolicDensity f x)
    {F : Set Hyperbolic.UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F) :
    IntegrableOn (hyperbolicDensity f) F := by
  let _ := cuspAction hΓ
  have := countable_group S
  obtain ⟨C, hC, hKC⟩ := Canon.exists_isCompact_subset_image
    S.proj_isCoveringMap.isLocalHomeomorph.isOpenMap (isCompact_compl_ends_gaugeBalls hΓ h hT)
    fun y _ => S.proj_surj y
  have ht : Continuous fun x : Hyperbolic.UpperHalfSpace => x.t :=
    continuous_snd.comp continuous_subtype_val
  have hc : Continuous (hyperbolicDensity f) :=
    (ht.pow 3).smul (hf.comp_continuous continuous_subtype_val fun x => x.t_pos)
  refine integrableOn_of_invariant hF hc (fun γ x => hinv γ.1 γ.2 x) hC fun x hx => ?_
  by_contra hne
  have hnot : S.proj x ∈ ((gaugeBalls hΓ h hT).ends
      (CompleteStructure.IsCuspCoordinates.projMap S))ᶜ := by
    rintro ⟨y, hy, hyx⟩
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_apply_eq.1 hyx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hy
    refine hne ?_
    rw [← hinv γ hγ x, hyperbolicDensity, hzero q _ hq, smul_zero]
  obtain ⟨y, hy, hyx⟩ := hKC hnot
  obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_apply_eq.1 hyx
  exact hx ⟨γ, hγ⟩ (by rw [show (⟨γ, hγ⟩ : S.Γ) • x = y from e]; exact hy)

/-- **The ordered tetrahedra of a gluing of the group form a cusped family of simplices**: vertices
at different parabolic fixed points, smoothness off the vertices, glued faces with opposite signs,
and the integral of an invariant density as their signed sum. -/
theorem exists_cellFamily (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {T : ℝ}
    (hT : 2 ≤ T) (hS : S.volume < ⊤) {n : ℕ} [NeZero n] {D : Canon.IdealGluing (Fin n)}
    (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) (hgroup : otherGroup S.Γ = D.group)
    {ord : Fin n → Equiv.Perm (Fin 4)} (hord : IsVertexOrder D ord) :
    letI := cuspAction hΓ
    ∃ (σ : Fin n → C(stdSimplex ℝ (Fin 4), (gaugeBalls hΓ h hT).Hat))
      (p : Fin n → Fin 4 → S.Cusp),
      (∀ t q, σ t (stdSimplex.vertex q) = (gaugeBalls hΓ h hT).ideal (p t q)) ∧
      (∀ t, Function.Injective (p t)) ∧
      (∀ t q, (p t q).1 = vectorPoint (D.vertex t (ord t q))) ∧
      (∀ (t : Fin n) (u : stdSimplex ℝ (Fin 4)), (∃ i j, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0) →
        σ t u ∈ range (gaugeBalls hΓ h hT).incl) ∧
      (∀ t, IsSmoothOffVertices fun u => completedCoords (σ t u)) ∧
      (∀ f, cellSign (D.vertex (orderedPair D ord f).1 ∘ ord (orderedPair D ord f).1) *
          (-1) ^ ((orderedPair D ord f).2 : ℕ) =
        -(cellSign (D.vertex f.1 ∘ ord f.1) * (-1) ^ (f.2 : ℕ))) ∧
      (∀ f : Fin n × Fin 4, ∃ γ : S.Γ,
        (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) =
            Hyperbolic.moebius (D.pairing f.1 (ord f.1 f.2)) ∧
        (∀ q, γ • p f.1 (f.2.succAbove q) =
          p (orderedPair D ord f).1 ((orderedPair D ord f).2.succAbove q)) ∧
        γ • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
          (σ (orderedPair D ord f).1).comp
            (SingularSubdivision.face 2 (orderedPair D ord f).2)) ∧
      ∀ f : ℂ × ℝ → ℂ, ContinuousOn f {y | 0 < y.2} →
        (∀ q, ∀ x ∈ (gaugeBalls hΓ h hT).ball q, f (coords x) = 0) →
        (∀ γ ∈ S.Γ, ∀ x, hyperbolicDensity f (γ x) = hyperbolicDensity f x) →
        ∀ F, IsFundamentalDomain S.Γ F →
          ∫ y in coords '' F, f y = ∑ t, (cellSign (D.vertex t ∘ ord t) : ℂ) *
            simplexIntegral f fun u => completedCoords (σ t u) := by
  let _ := cuspAction hΓ
  let p : Fin n → Fin 4 → S.Cusp := fun t q =>
    ⟨vectorPoint (orderedVertices D ord t q),
      isParabolicFixedPoint_vertex hΓ hS hD hp hgroup t (ord t q)⟩
  have hB : ∀ q, (gaugeBalls hΓ h hT).nhd q =
      CompleteStructure.IsCuspCoordinates.deepNhd q.1 := fun _ => rfl
  have hv := isIndependent_orderedVertices hD ord
  refine ⟨fun t => cellHat (gaugeBalls hΓ h hT) hB (hv t) (p := p t) fun _ => rfl, p,
    fun t q => cellHatValue_of_eq_single _ _ _ (u := stdSimplex.vertex q) rfl,
    fun t i j hij => injective_vectorPoint (hv t) (congrArg Subtype.val hij),
    fun _ _ => rfl,
    fun t u hu => ⟨_, (cellHatValue_of_mem _ _ _ (mem_weightSimplex_of_two hu)).symm⟩,
    fun t => isSmoothOffVertices_cellHat _ hB (hv t) fun _ => rfl,
    fun f => hord.sign_orderedPair hD f,
    fun f => ?_,
    fun f hf hzero hinv F hF => ?_⟩
  · exact exists_smul_cellHat_face (hΓ := hΓ) hD hord hgroup
      (gaugeBalls hΓ h hT) hB (p := p) (fun _ _ => rfl) f
  · exact setIntegral_image_coords_eq_sum_simplexIntegral hD hp hgroup hinv hF
      (integrableOn_hyperbolicDensity_of_ball hΓ h hT hf hzero hinv hF) ord
      fun t u hu => completedCoords_cellHat _ hB (hv t) (fun _ => rfl) hu

end VolumeConjecture.Expansion

end
