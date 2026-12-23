import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatShadow
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeValue
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RimBlocks

/-!
# Flat links with the same blocks over discs

Flat links of a thickened surface that agree outside finitely many discs, and in each disc join no
two points of one of three blocks of its rim, have proportional classes in the skein module.

## Main results

* `Canon.FramedLink.IsFlat.exists_smul_mk_eq_of_blocks`
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

namespace FramedLink

variable [FiniteDimensional ℝ E] [T2Space F] [SecondCountableTopology F] [I.Boundaryless]
  (hE : finrank ℝ E = 2)
  {o : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {K : Type*} [Field K] {A : Kˣ} (hA : -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0)
  {k : ℕ} {W : Fin k → FibreWindow I o (Prod.fst : F × openUnitInterval → F)}
  (hdisj : Pairwise (Disjoint on fun j => (W j).closedDisc 1)) {r : ℝ} (hr : r ^ 2 < 1)
  {blk : Fin k → ℝ → Fin 3} (hm : ∀ j, Monotone (blk j))

include hE hA hdisj hr hm in
/-- Flat links that agree outside discs and join no two points of a block have proportional
classes. -/
theorem IsFlat.exists_smul_mk_eq_of_blocks (x₀ : F) (hL : L.IsFlat) (hL' : L'.IsFlat)
    (hsh : L.shadow \ ⋃ j, (W j).closedDisc r = L'.shadow \ ⋃ j, (W j).closedDisc r)
    (ht : ∀ j, (W j).IsTransverseToRim L) (ht' : ∀ j, (W j).IsTransverseToRim L')
    (hpole : ∀ j, ∀ y ∈ (W j).rim L, invFun (W j).base y.1 ≠ (0, -1))
    (hb : ∀ j, ∀ y ∈ (W j).rim L, ∀ z ∈ (W j).rim L, (W j).IsJoined L y z →
      blk j ((W j).rimPlace y) = blk j ((W j).rimPlace z) → z = y)
    (hb' : ∀ j, ∀ y ∈ (W j).rim L', ∀ z ∈ (W j).rim L', (W j).IsJoined L' y z →
      blk j ((W j).rimPlace y) = blk j ((W j).rimPlace z) → z = y) :
    ∃ s : K, s ≠ 0 ∧ SkeinModule.mk o K A L = s • SkeinModule.mk o K A L' := by
  have hps := isIntervalBundleWithZeroSection_prod I F
  have hrim : ∀ j, Prod.fst '' (W j).rim L = Prod.fst '' (W j).rim L' := by
    suffices key : ∀ {T T' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
        T.shadow \ ⋃ i, (W i).closedDisc r = T'.shadow \ ⋃ i, (W i).closedDisc r →
        ∀ j, Prod.fst '' (W j).rim T ⊆ Prod.fst '' (W j).rim T' from
      fun j => (key hsh j).antisymm (key hsh.symm j)
    intro T T' h j
    rintro _ ⟨y, ⟨hy, q, hq, rfl⟩, rfl⟩
    have hq1 : planeProj q ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1 ^ 2} := by
      simpa [axisDistSq, planeProj] using hq.le
    have hout : ((W j).space q).1 ∉ ⋃ i, (W i).closedDisc r := by
      rintro hu
      obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hu
      rw [(W j).proj_space] at e
      obtain rfl : i = j := by
        by_contra hne
        refine (hdisj hne).notMem_of_mem_left ⟨z, ?_, e⟩ ⟨_, hq1, rfl⟩
        exact (show z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 from hz).trans (by linarith)
      rw [(W i).isSurfaceWindow.2.1 e] at hz
      have : axisDistSq q ≤ r ^ 2 := by simpa [axisDistSq, planeProj] using hz
      linarith [show axisDistSq q = 1 from hq]
    obtain ⟨y', hy', e⟩ := (h.subset ⟨⟨_, hy, rfl⟩, hout⟩).1
    obtain ⟨q', rfl, hq'⟩ := (W j).exists_space_eq
      (y := y') ⟨planeProj q, ((W j).proj_space q).symm.trans e.symm⟩
    refine ⟨_, ⟨hy', q', ?_, rfl⟩, e⟩
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 ((W j).planeProj_eq (e.trans ((W j).proj_space q)))
    simp only [planeProj] at h0 h1
    show axisDistSq q' = 1
    rw [axisDistSq, h0, h1]
    exact hq
  have hsimple : ∀ {T : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}, T.IsFlat →
      ∀ j, (W j).IsSimpleOverDisc T := fun hT j => hT.injOn_fst.mono inter_subset_left
  have key := FramedLink.pow_smul_mk_eq_of_sameJoins (R := K) (A := A) hps hE x₀ hdisj hr hsh
    hL.isRegularShadow hL'.isRegularShadow hL.shadowCrossings_eq_empty
    hL'.shadowCrossings_eq_empty
    (fun _ => hL.isVerticallyFramed.differential_fst_eq_zero)
    (fun _ => hL'.isVerticallyFramed.differential_fst_eq_zero) ht ht'
    fun j y hy z hz y' hy' z' hz' ey ez => FibreWindow.isJoined_iff_of_blocks
      hps.isLineFibred.contMDiff.continuous (ht j) (ht' j) (hsimple hL j) (hsimple hL' j)
      (hpole j) (hrim j) (hm j) (hb j) (hb' j) hy hz hy' hz' ey ez
  refine ⟨((-(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) ^ ∑ j, (W j).discCircles L')⁻¹ *
    (-(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) ^ ∑ j, (W j).discCircles L,
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ hA)) (pow_ne_zero _ hA), ?_⟩
  rw [mul_smul, ← key, inv_smul_smul₀ (pow_ne_zero _ hA)]

end FramedLink

end Canon

end
