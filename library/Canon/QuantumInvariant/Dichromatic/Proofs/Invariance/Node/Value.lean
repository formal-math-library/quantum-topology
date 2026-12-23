/-
Existence and uniqueness of the values of nodes.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.StabilisedWord
import Canon.Lemmas.HandleCalculus.Proofs.SurgeryReading
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Transport
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Pair.PairInvariance

/-!
# Existence and uniqueness of the values of nodes

A regular node with a connected level has a value: the level is surgery on a framed link and the
framed circles are pushed off the new solid tori.  It has one value only, as two copies of the
level differ by an orientation preserving diffeomorphism and pair values do not depend on the
surgery link.

## Main results

* `HandleCalculus.exists_hasNodeValue`: a regular node with connected level has a value.
* `HandleCalculus.HasNodeValue.eq`: the value of a regular node is unique.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module Set Function
open scoped Manifold ContDiff Real
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold toSphereThree gaussSum
  gaussSumInv FramedLink IsFramedLinkBand)

namespace HandleCalculus

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The framed circles of the tubes of a regular node form a framed link in a copy of its
level. -/
theorem IsLevelCopy.exists_isFramedLinkBand {N : Cerf.Node M} (hN : N.IsRegular)
    {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (h : IsLevelCopy N o Y j) :
    ∃ T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier, IsFramedLinkBand T ∧
      ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t := by
  obtain ⟨S, -, hS, hjS, -⟩ := h.exists_bands hN
  have hd : ∀ i p, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) p := fun i p =>
    (hS i).mdifferentiableAt (by simp)
  let T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier := fun i t =>
    tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) ⟨(2 * π * t, 0), ((0 : ℝ), (1 : ℂ))⟩
  have hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t := fun i t => by
    show tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) _) = _
    rw [← tangentMap_comp_at _ (h.1.mdifferentiableAt (by simp)) (hd i _),
      show j ∘ S i = N.tube i from funext (hjS i)]
    rfl
  have hper : ∀ i t, nodeBand N i (t + 1) = nodeBand N i t := fun i t => by
    have hper' := hN.isTubeSystem.periodic i
    set q : ℝ × ℂ := (2 * π * t, 0)
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (I'' := 𝓡 4) (f := fun p : ℝ × ℂ => (p.1 + 2 * π, p.2)) q
      ((hN.isTubeSystem.contMDiff i).mdifferentiableAt (by simp))
      ((mdifferentiableAt_fst.add mdifferentiableAt_const).prodMk mdifferentiableAt_snd)
    rw [show N.tube i ∘ (fun p : ℝ × ℂ => (p.1 + 2 * π, p.2)) = N.tube i from
      funext fun p => hper' p.1 p.2] at hc
    have hD : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun p : ℝ × ℂ => (p.1 + 2 * π, p.2)) q ((0 : ℝ), (1 : ℂ)) = ((0 : ℝ), (1 : ℂ)) := by
      have hl := ((((hasDerivAt_id q.1).add_const (2 * π)).hasFDerivAt.hasMFDerivAt).comp q
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) q)).prodMk
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) q)
      exact (DFunLike.congr_fun hl.mfderiv ((0 : ℝ), (1 : ℂ))).trans
        (Prod.ext (zero_smul ℝ (1 : ℝ)) rfl)
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show N.tube i (2 * π * (t + 1), 0) = N.tube i (2 * π * t, 0)
      rw [mul_add, mul_one, hper']
    · show mfderiv _ _ (N.tube i) (2 * π * (t + 1), 0) ((0 : ℝ), (1 : ℂ)) =
        mfderiv _ _ (N.tube i) q ((0 : ℝ), (1 : ℂ))
      rw [hc, show (2 * π * (t + 1), (0 : ℂ)) = (q.1 + 2 * π, q.2) by simp [q, mul_add]]
      exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube i) (q.1 + 2 * π, q.2))
        hD).symm
  refine ⟨T, ⟨fun i => ?_, fun i t => ?_, fun i l s t hst => ?_, fun i t => ?_⟩, hT⟩
  · refine ((hS i).contMDiff_tangentMap (m := ∞) (by simp)).comp ?_
    refine (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (M := ℝ)
      (M' := ℂ) (n := ∞)).comp (f := fun t : ℝ =>
      ((⟨2 * π * t, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
        (⟨(0 : ℂ), (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))) (ContMDiff.prodMk ?_ contMDiff_const)
    have h' : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun t : ℝ => (2 * π * t, (0 : ℝ)) :=
      ((contDiff_const.mul contDiff_id).contMDiff).prodMk contMDiff_const
    rw [chartedSpaceSelf_prod] at h'
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ)) (n := ∞)).comp h'
  · exact h.tangentMap_injective ((hT i _).trans ((hper i t).trans (hT i t).symm))
  · have he : N.tube i (2 * π * s, 0) = N.tube l (2 * π * t, 0) := by
      rw [← hjS, ← hjS]
      exact congrArg j hst
    obtain ⟨rfl, -, k, hk⟩ := hN.isTubeSystem.injective i l _ _ 0 0 he
    exact ⟨rfl, -k, by
      have : 2 * π ≠ 0 := by positivity
      field_simp at hk
      push_cast
      linarith⟩
  · have hv : Canon.curveVelocity (𝓡 3) (fun u => (T i u).proj) t =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (2 * π * t, 0) ((2 * π : ℝ), (0 : ℂ)) := by
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (S i ∘ fun u : ℝ => (2 * π * u, (0 : ℂ))) t (1 : ℝ) = _
      have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
          (fun u : ℝ => (2 * π * u, (0 : ℂ))) t
          ((ContinuousLinearMap.toSpanSingleton ℝ (2 * π)).prod 0) :=
        HasMFDerivAt.prodMk (by simpa using
          ((hasDerivAt_id t).const_mul (2 * π)).hasFDerivAt.hasMFDerivAt)
          (hasMFDerivAt_const (0 : ℂ) t)
      rw [((hd i _).hasMFDerivAt.comp t hl).mfderiv]
      show mfderiv _ _ (S i) _ ((1 : ℝ) • (2 * π), (0 : ℂ)) = _
      rw [one_smul]
    rw [hv]
    let D : ℝ × ℂ →ₗ[ℝ] E3 := (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i)
      (2 * π * t, 0)).toLinearMap
    have hDi : Injective D := fun a b e => hN.isTubeSystem.mfderiv_injective i (2 * π * t, 0) <| by
      rw [show N.tube i = j ∘ S i from (funext (hjS i)).symm,
        mfderiv_comp _ (h.1.mdifferentiableAt (by simp)) (hd i _)]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) j _) e
    have hli : LinearIndependent ℝ ![((2 * π : ℝ), (0 : ℂ)), ((0 : ℝ), (1 : ℂ))] := by
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      simp [Prod.ext_iff, Real.pi_ne_zero] at hab
      exact hab
    have h2 := hli.map' D (LinearMap.ker_eq_bot.2 hDi)
    rw [← FinVec.map_eq] at h2
    exact h2

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- A regular node with a connected level has a value. -/
theorem exists_hasNodeValue [T2Space M] [CompactSpace M] {N : Cerf.Node M} (hN : N.IsRegular)
    (hc : IsConnected N.level) (u : SimpleClass C → k) (c r : k)
    (o : Manifold.Orientation (𝓡 4) M) : ∃ z, HasNodeValue u c r N o z := by
  obtain ⟨Y, j, hj⟩ := exists_isLevelCopy hN o
  have : ConnectedSpace Y.carrier := by
    have h1 : IsConnected (j '' univ) := by rwa [image_univ, hj.2.2.1]
    have : Nonempty Y.carrier := by
      obtain ⟨-, y, -, rfl⟩ := h1.nonempty
      exact ⟨y⟩
    exact { toNonempty := this
            toPreconnectedSpace :=
              ⟨hj.2.1.toIsInducing.isPreconnected_image.1 h1.isPreconnected⟩ }
  obtain ⟨T, hTb, hT⟩ := hj.exists_isFramedLinkBand hN
  let L : FramedLink (𝓡 3) Y.carrier := ⟨N.count, T, hTb⟩
  obtain ⟨F, X, hX, hXY⟩ := ClosedOrientedManifold.exists_isPresentedBy Y
  obtain ⟨τ, ψ₀, σ₀, hτ, g₀, -⟩ := hX.exists_gluing_avoiding isClosed_empty (empty_disjoint _)
  obtain ⟨e, he⟩ := hXY.exists_diffeomorph
  obtain ⟨D, -, g', -, hoff⟩ := (g₀.comp_diffeomorph e he).exists_general_position (n := 0) (σ := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ L
  obtain ⟨R, ι, hd, hR⟩ := exists_framedLink_tangentMap_eq g' L hoff
  have hd' : Disjoint (Canon.Skein.WritheForm.toSpatial R).toFramedLink.image
      F.toFramedLink.image := (image_toFramedLink F).symm ▸ hd
  exact ⟨_, Y, j, T, F, Canon.Skein.WritheForm.toSpatial R, ι, hj, hT,
    ⟨hd', τ, _, _, hτ, g', fun i t => (hR i t).symm⟩, rfl⟩

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Canon.IsFusionCategory k C]

/-- **The value of a regular node is unique.** -/
theorem HasNodeValue.eq (hp : gaussSum k C ≠ 0) (hq : gaussSumInv k C ≠ 0)
    {u : SimpleClass C → k} {c r : k}
    {N : Cerf.Node M} (hN : N.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {z z' : k}
    (h : HasNodeValue u c r N o z) (h' : HasNodeValue u c r N o z') : z = z' := by
  obtain ⟨Y, j, T, F, K, e, hj, hT, hP, rfl⟩ := h
  obtain ⟨Y', j', T', F', K', e', hj', hT', hP', rfl⟩ := h'
  obtain ⟨φ, hφ, hpres⟩ := hj.exists_diffeomorph hN hj'
  have hP₁ : IsPairPresentation Y' T' F K e := hP.map φ hpres fun i t => by
    refine hj'.tangentMap_injective ?_
    rw [← tangentMap_comp_at _ (hj'.1.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp)), show j' ∘ φ = j from funext hφ, hT, hT']
  obtain ⟨n, hn, hn'⟩ := nullity_eq_of_isPairPresentation hP₁ hP'
  have hcount : oneHandleCount F = oneHandleCount F' := by
    simp only [oneHandleCount, hn, hn', Nat.add_sub_cancel_left]
  rw [hcount, pairValue_eq_of_isPairPresentation hp hq hP₁ hP' fun _ => u]

end HandleCalculus

end
