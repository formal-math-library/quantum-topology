/-
The expansion at a braid closure from a certified gluing and the expansion of its values.
-/
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.IdentityLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.KnotLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SmoothPositive
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.StructureIndependence
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ClosureStructure
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate

/-!
# The expansion at a braid closure from its certificates

The positive structure on the complement of a braid closure with a certified gluing and a
certified representation can be moved to have exactly the group of the pairings, and it has a
gauge.  So its Chern–Simons invariant is that of the gluing, and an expansion of the values whose
rate is, modulo `π / 2`, the value of the gluing is the expansion of the statements.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.exists_structure_of_closure`
* `VolumeConjecture.Expansion.SmallKnots.hasKashaevExpansion_of_value`
-/

noncomputable section

open scoped ContDiff Manifold MatrixGroups Real
open Filter Asymptotics Metric Hyperbolic

namespace VolumeConjecture.Expansion.SmallKnots

variable {n m : ℕ} {G : GluingData n} {u : ℂ} {w : List (Fin (m - 1) × Bool)}
  {C : HolonomyData n (Canon.BraidWord.closureDiagram w)}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A meridian of a structure carried along a homeomorphism gives a gauge of the structure. -/
theorem exists_isGauge_of_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Canon.LinkDiagram} (hD : D.IsKnotDiagram) {S : CompleteStructure X}
    (hΓ : S.IsOriented) (hS : S.volume ≠ ⊤) (f : Y ≃ₜ X)
    (h : ∃ (ρ : D.WirtingerGroup →* (S.transport f).Γ) (a : SL(2, ℂ)) (c : ℂ)
      (x : Fin D.numCrossings × Fin 4), Function.Bijective ρ ∧
      (ρ (D.arcGen x)).1 = moebius a * translation c * (moebius a)⁻¹) :
    ∃ g, S.IsGauge g := by
  obtain ⟨ρ, a, c, x, hρ, hμ⟩ := h
  exact exists_isGauge_of_meridian hΓ hS.lt_top hD ρ hρ x hμ

/-- The smooth positive structure on the complement of a braid closure has a gauge. -/
theorem exists_isGauge_of_closure
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    {oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (S : CompleteStructure ↥L₀.toSphere.complement) (hpos : S.IsPositive oU)
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (Hyperbolic.CoordinateModels.logChart x))
    (hvol : S.volume ≠ ⊤) (v₀ : Fin (Canon.BraidWord.closureDiagram w).numCrossings × Bool) :
    ∃ g, S.IsGauge g := by
  obtain ⟨M, hM, hproj⟩ := hw.closureDiagram_represents
  obtain ⟨ι, hι⟩ := Knot.Link.exists_isotopicB_ofPeriodOne hM
  obtain ⟨V⟩ := hproj.nonempty_visits
  obtain ⟨g, hgo, hg⟩ := exists_diffeomorph_of_isotopicB hι.toSphere
  obtain ⟨φ, hφ⟩ := exists_complement_diffeomorph g hg
  obtain ⟨oU', hU'⟩ := exists_preserves_subtype_val (K := (Knot.Link.ofPeriodOne M ι).toSphere)
  obtain ⟨ρ, a, t, hρ, hμ, -, -⟩ := Orientation.exists_holonomy V
    (Fin.equiv_iff_eq.1 ⟨ι⟩).symm (Knot.Link.sphereImage_eq_carrier_toSphere M ι).symm hU'
    (S.transport φ.symm.toHomeomorph)
    (isPositive_transport φ (preserves_complement hgo hφ hU hU') hpos)
    (contMDiff_transport φ hsm) (by rwa [CompleteStructure.transport_volume]) v₀
  exact exists_isGauge_of_transport (Kashaev.isKnotDiagram_closureDiagram_of_isClosure hw)
    (fun γ hγ => MonoidHom.mem_range.2 (exists_moebius_eq_of_isPositive hpos hγ)) hvol
    φ.symm.toHomeomorph ⟨ρ, a, 1, _, hρ, hμ⟩

/-- **The structure of the value theorem**: positive, of finite volume, with a gauge, and with
exactly the group of the pairings. -/
theorem exists_structure_of_closure [Nonempty (Fin n)] (hV : G.IsValid)
    (hu : G.root.IsRoot u) (hC : C.isValid G = true)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (e : ↥L₀.toSphere.complement ≃ₜ Quot (G.gluing u).Glue)
    {oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    ∃ S : CompleteStructure ↥L₀.toSphere.complement, S.IsPositive oU ∧ S.volume ≠ ⊤ ∧
      (∃ g, S.IsGauge g) ∧ otherGroup S.Γ = (G.gluing u).group := by
  obtain ⟨S₁, -, hfin₁⟩ := (isHyperbolic_and_volume_of_gluing hV hu e).1
  obtain ⟨S, hpos, hloc, hvol⟩ := exists_isPositive_isLocalDiffeomorph oU S₁
  have hfin : S.volume ≠ ⊤ := hvol ▸ hfin₁.ne
  obtain ⟨S₀, A, hΓ, -, hA⟩ :=
    exists_moebius_conj_of_closure hV hu hC hw e hU S hpos hloc.contMDiff hfin
  obtain ⟨f, hf⟩ := exists_isGauge_of_closure hw hU S hpos hloc.contMDiff hfin C.start
  refine ⟨S.moved (moebius A⁻¹), isPositive_moved hpos _, (moved_volume S _).symm ▸ hfin,
    ⟨_, isGauge_moved hf A⁻¹⟩, ?_⟩
  rw [← hΓ]
  show otherGroup (S.Γ.map (MulAut.conj (moebius A⁻¹)).toMonoidHom) = _
  rw [hA, Subgroup.map_map]
  congr 1
  convert Subgroup.map_id S₀.Γ using 2
  ext1 γ
  show moebius A⁻¹ * (moebius A * γ * (moebius A)⁻¹) * (moebius A⁻¹)⁻¹ = γ
  rw [map_inv]
  group

/-- **The expansion from the value.** If the Chern–Simons invariant is minus the real part of `R`,
and `2π i ς` is `R` modulo `π²`, an expansion of the values with rate `ς` is that of the
statements. -/
theorem hasKashaevExpansion_of_value
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {oU : Manifold.Orientation (𝓡 3) ↥K.complement} {R ς a : ℂ} {κ : ℕ → ℂ} {k : ℤ}
    {v : ℕ → ℂ} (hcs : IsChernSimonsInvariant oU (-R.re))
    (hrate : 2 * π * Complex.I * ς = R + k * (π : ℂ) ^ 2)
    (hvol : (Hyperbolic.volume ↥K.complement).toReal = 2 * π * ς.re)
    (hv : ∀ᶠ N in atTop, kashaevValue K N = v N) (ha : a ≠ 0)
    (hexp : ∀ d : ℕ,
      (fun N : ℕ => v N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * a) -
          (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) :
    HasKashaevExpansion K oU := by
  have hc : IsChernSimonsInvariant oU (2 * π * ς.im) := by
    refine ⟨hcs.1, fun S g F h₁ h₂ h₃ h₄ => ?_⟩
    rw [← hcs.2 S g F h₁ h₂ h₃ h₄, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-k, ?_⟩
    have := congrArg Complex.re hrate
    simp [pow_two] at this
    simp [pow_two]
    linarith
  refine ⟨ς, _, a, κ, ha, hc, ?_, fun d _ => (hexp d).congr' ?_ EventuallyEq.rfl⟩
  · rw [hvol]
    push_cast
    conv_lhs => rw [← Complex.re_add_im ς]
    ring
  · filter_upwards [hv] with N hN
    rw [hN]

end VolumeConjecture.Expansion.SmallKnots

end
