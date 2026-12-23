/-
The birth of a pair of indices two and three read off a surgery link.
-/
import Canon.Bridge.Proofs.Kirby.PairPresentation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Coordinates
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Narrow
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap

/-!
# Births of pairs of indices two and three

The new tube of such a birth is moved to a small planar unknot off the surgery link.  In space it
is a split loop of framing number zero.

## Main results

* `HandleCalculus.exists_pairPresentation_of_isBirthTwoThree`
-/

noncomputable section

open Set Function Metric Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree rimPoint)

namespace HandleCalculus

open Cerf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The framed core of a planar tube, scaled and moved into an embedded domain. -/
theorem nodeBand_planar {Φ : ℂ × ℝ → M} (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain)
    {q : ℂ × ℝ} {ε : ℝ} (hq : ∀ p ∈ unknotDomain, q + ε • p ∈ unknotDomain) {T : ℝ × ℂ → M}
    (hT : ∀ s w, T (s, w) = Φ (q + ε • planarTube s (squash w))) (t : ℝ) :
    (⟨T (2 * π * t, 0),
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (2 * π * t, 0) ((0 : ℝ), (1 : ℂ))⟩ :
        TangentBundle (𝓡 4) M) =
      ⟨Φ (q + ε • planarTube (2 * π * t) 0),
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ (q + ε • planarTube (2 * π * t) 0)
          (ε • (((1 / 8 : ℝ) • rimPoint t, 0) : ℂ × ℝ))⟩ := by
  set s := 2 * π * t
  let P : ℝ × ℂ → ℂ × ℝ := fun x => q + ε • planarTube x.1 (squash x.2)
  have hmem : P (s, 0) ∈ unknotDomain :=
    hq _ (planarTube_mem_unknotDomain (norm_squash_lt_one _).le _)
  have hP : ContDiff ℝ ∞ P := contDiff_const.add ((contDiff_planarTube.comp
    (contDiff_fst.prodMk (contDiff_squash.comp contDiff_snd))).const_smul ε)
  obtain ⟨g, -, -, -, -, hg1, -, hgD⟩ := exists_narrowing
  have hsq : HasFDerivAt squash (ContinuousLinearMap.id ℝ ℂ) 0 := hg1 1 le_rfl ▸ hgD 1
  -- the derivative along the first normal vector
  have hline : HasDerivAt (fun r : ℝ => ((s, (r : ℂ)) : ℝ × ℂ)) ((0 : ℝ), (1 : ℂ)) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
  have hsr : HasDerivAt (fun r : ℝ => squash (r : ℂ)) 1 0 := by
    have := hsq.comp_hasDerivAt_of_eq (0 : ℝ)
      (show HasDerivAt (fun r : ℝ => (r : ℂ)) 1 0 by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    exact this
  have hre : HasDerivAt (fun r : ℝ => (squash (r : ℂ)).re) 1 0 := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsr
  have him : HasDerivAt (fun r : ℝ => (squash (r : ℂ)).im) 0 0 := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsr
  have hpl : HasDerivAt (fun r : ℝ => planarTube s (squash (r : ℂ)))
      ((1 / 8 : ℝ) • rimPoint t, 0) 0 := by
    have h1 := (((hre.div_const 8).const_add 1).ofReal_comp.mul_const
      ((Circle.exp s : Circle) : ℂ)).prodMk (him.div_const 8)
    have e : ((Circle.exp s : Circle) : ℂ) = rimPoint t := by
      rw [Circle.coe_exp, Canon.rimPoint_eq]
    simpa [planarTube, e, Complex.real_smul] using h1
  have hPd : fderiv ℝ P (s, 0) ((0 : ℝ), (1 : ℂ)) =
      ε • (((1 / 8 : ℝ) • rimPoint t, 0) : ℂ × ℝ) := by
    have h2 := (hP.differentiable (by simp) (s, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)
    exact h2.unique ((hpl.const_smul ε).const_add q)
  have hTP : T = Φ ∘ P := funext fun x => hT x.1 x.2
  have hbase : P (s, 0) = q + ε • planarTube s 0 := by simp [P]
  have e2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ) P (s, 0) = fderiv ℝ P (s, 0) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  rw [hTP, mfderiv_comp (s, (0 : ℂ)) (((hΦ _ hmem).contMDiffAt
    (isOpen_unknotDomain.mem_nhds hmem)).mdifferentiableAt (by simp))
    ((contMDiff_cylinder hP).mdifferentiableAt (by simp))]
  refine Bundle.TotalSpace.ext (congrArg Φ hbase) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ (P (s, 0))
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ) P (s, 0) ((0 : ℝ), (1 : ℂ))) = _
  rw [e2, hbase]
  exact congrArg _ hPd

/-- **The circle of a birth of indices two and three in space.** If a link with loops presents
the level of a node, then some node isotopic to one born from it has the same level and is
presented by the link with the loops and one loop more, of framing number zero and on the edge
of a disc off the others. -/
theorem exists_pairPresentation_of_isBirthTwoThree [T2Space M] {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) (h : N.IsBirthTwoThree N')
    {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier} {F K : SpatialFramedLink}
    {e₀ : Fin N.count ≃ Fin K.numComponents} (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t)
    (hp : IsPairPresentation Y T F K e₀) :
    ∃ (N'' : Cerf.Node M) (T' : Fin N''.count → ℝ → TangentBundle (𝓡 3) Y.carrier)
      (L : SpatialFramedLink) (hKL : K.IsApart L)
      (e'' : Fin N''.count ≃ Fin (K.join L hKL).numComponents),
      N''.IsRegular ∧ N'.IsTubeIsotopy N'' ∧ IsLevelCopy N'' o Y j ∧
        (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T' i t) = nodeBand N'' i t) ∧
        IsPairPresentation Y T' F (K.join L hKL) e'' ∧
        L.numComponents = 1 ∧ (∀ i, L.framingNumber i = 0) ∧
        ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ d ∧
          (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (closedBall 0 1) ∧
          (∀ i t, L.curve i t = d (rimPoint t)) ∧
          ∀ z, ‖z‖ ≤ 1 → d z ∉ K.toFramedLink.image ∪ F.toFramedLink.image := by
  obtain ⟨hlow, hlev⟩ := And.intro h.1 h.2.1
  obtain ⟨e, Φ, hΦ, hΦi, hΦd, hΦl, hdis, hsmall⟩ := exists_isTubeIsotopy_small_unknot hN' h
  obtain ⟨hKF, τ, ψ, σ, hτ, g, hread⟩ := hp
  obtain ⟨q, ε, G, hε, hG, hGi, hcoord⟩ :=
    exists_space_coordinates hN hj g hΦ hΦi hΦd hΦl
  obtain ⟨S, hS, hiso, hold, hnew⟩ := hsmall q ε hε fun p hp => (hcoord p hp).1
  set N'' := N'.withTube S
  have hN'' : N''.IsRegular := hN'.withTube hS
  have hj'' : IsLevelCopy N'' o Y j := hj.of_low_eq hN hN'' hlow hlev
  -- the loop in space
  have himm : ∀ p ∈ unknotDomain, Injective (fderiv ℝ G p) := fun p hp a b e' => by
    have h1 := tangentMap_space_coordinates hj g hΦ hG hcoord hp a
    rw [e', tangentMap_space_coordinates hj g hΦ hG hcoord hp b] at h1
    exact (smul_right_injective (ℂ × ℝ) hε.ne' (hΦd _ (hcoord p hp).1
      (eq_of_heq (Bundle.TotalSpace.ext_iff.1 h1).2))).symm
  obtain ⟨L, hL, hLc, hLf, hLn, d, hd, hdimm, hdinj, hdrim, hdG⟩ :=
    exists_small_unknot hG hGi himm
  have hmemF : ∀ p ∈ unknotDomain, G p ∉ F.toFramedLink.image := fun p hp => by
    rw [image_toFramedLink F]
    exact (hcoord p hp).2.1
  have hmemK : ∀ p ∈ unknotDomain, G p ∉ K.toFramedLink.image := fun p hp hm => by
    rw [image_toFramedLink K] at hm
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    obtain ⟨i, rfl⟩ := e₀.surjective i
    have h1 := congrArg (fun b => (tangentMap (𝓡 3) (𝓡 4) j b).proj) (hread i t)
    simp only [hT i t] at h1
    have h2 : Φ (q + ε • p) = N.tube i (2 * π * t, 0) := by
      rw [← (hcoord p hp).2.2, ← ht]
      exact h1
    exact disjoint_left.1 (hdis i) (mem_image_of_mem Φ (hcoord p hp).1)
      (h2 ▸ mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_self zero_le_one⟩)
  have hLG : ∀ i t, ∃ p ∈ unknotDomain, L.curve i t = G p := fun i t =>
    ⟨_, planarTube_mem_unknotDomain (by simp) _, hLc i t⟩
  have hKL : K.IsApart L := fun a b s t e' => by
    obtain ⟨p, hp, hp'⟩ := hLG b t
    refine hmemK p hp ?_
    rw [← hp', ← e', image_toFramedLink K]
    exact mem_iUnion.2 ⟨a, s, rfl⟩
  have hK : K.IsApart F := isApart_of_disjoint hKF
  have hK'F : Disjoint (K.join L hKL).toFramedLink.image F.toFramedLink.image := by
    rw [image_join]
    refine hKF.union_left (disjoint_left.2 fun x hx hx' => ?_)
    rw [image_toFramedLink L] at hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, hp'⟩ := hLG i t
    exact hmemF p hp (hp' ▸ hx')
  -- the loops of the new node
  let l₀ : Fin L.numComponents := ⟨0, by omega⟩
  let χ := ψ ∘ toSphereThree
  let T' : Fin N''.count → ℝ → TangentBundle (𝓡 3) Y.carrier := fun i t =>
    tangentMap (𝓡 3) (𝓡 3) χ ((K.join L hKL).toFramedLink.band
      (finSumFinEquiv ((e.symm i).map e₀ fun _ => l₀)) t)
  have hL1 : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  let e'' : Fin N''.count ≃ Fin (K.join L hKL).numComponents :=
    e.symm.trans ((Equiv.sumCongr e₀ ⟨fun _ => l₀, fun _ => (), fun _ => rfl,
      fun _ => Subsingleton.elim _ _⟩).trans finSumFinEquiv)
  have hT' : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T' i t) = nodeBand N'' i t := fun i t => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · have hk := hold i (2 * π * t)
      simp only [T', Equiv.symm_apply_apply, Sum.map_inl, band_join hKL]
      refine (congrArg (tangentMap (𝓡 3) (𝓡 4) j) (hread i t)).trans ((hT i t).trans ?_)
      exact Bundle.TotalSpace.ext hk.1.symm (heq_of_eq (DFunLike.congr_fun hk.2.symm _))
    · simp only [T', Equiv.symm_apply_apply, Sum.map_inr, band_join hKL]
      refine Eq.trans ?_ (nodeBand_planar hΦ (fun p hp => (hcoord p hp).1) hnew t).symm
      have hb : L.toFramedLink.band l₀ t = (⟨G (planarTube (2 * π * t) 0),
          fderiv ℝ G (planarTube (2 * π * t) 0) ((1 / 8 : ℝ) • rimPoint t, 0)⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
        Bundle.TotalSpace.ext (hLc l₀ t) (heq_of_eq (hLf l₀ t))
      refine (congrArg (fun b => tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) χ b)) hb).trans
        ?_
      exact tangentMap_space_coordinates hj g hΦ hG hcoord
        (planarTube_mem_unknotDomain (by simp) _) _
  refine ⟨N'', T', L, hKL, e'', hN'', hiso, hj'', hT', ⟨hK'F, τ, ψ, σ, hτ, g, fun i t => rfl⟩,
    hL, hLn, d, hd, hdimm, hdinj, hdrim, fun z _ => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hdG z
  rw [← hp']
  exact fun hm => hm.elim (hmemK p hp) (hmemF p hp)

end HandleCalculus

end
