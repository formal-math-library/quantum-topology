import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.TQFT.Extended.Transport
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The cylindrical part of a signed surface

Where a signed surface in `ℝ × V` is the cylinder on a signed curve, it is parametrised by the
curve and the height. This parametrisation is a local diffeomorphism, and for signs in `ℤˣ` it
reverses the product orientation, the curve first, as the sign of a cylinder is read on frames
which begin along the line.

## Main definitions

* `SignedSubmanifold.endPoint`: the parametrisation.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- The product of the orientation of the line of a sign and of an oriented line is carried to the
orientation of the plane with a sign by a map which takes the two unit vectors to the columns of a
map of determinant of the matching sign. -/
theorem preservesOrientation_prod_signedOrientation {G : Type*} [AddCommGroup G] [Module ℝ G]
    [FiniteDimensional ℝ G] (hG : finrank ℝ G = 1) {o : Orientation ℝ G (Fin (finrank ℝ G))} {g : G}
    (hg : IsPositiveFrame o fun _ ↦ g) {s t : ℤˣ}
    (D : EuclideanSpace ℝ (Fin 1) × G →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : (0 < LinearMap.det ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
        ![D (EuclideanSpace.basisFun (Fin 1) ℝ 0, 0), D (0, g)]) ∧ s = t) ∨
      (LinearMap.det ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
        ![D (EuclideanSpace.basisFun (Fin 1) ℝ 0, 0), D (0, g)]) < 0 ∧ s = -t)) :
    PreservesOrientation D (prodOrientation (SignedSubmanifold.signedOrientation 1 s) o)
      (SignedSubmanifold.signedOrientation 2 t) := by
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0 with he₁
  set b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  set B := b₂.constr ℝ ![D (e₁, 0), D (0, g)]
  set K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × G :=
    b₂.constr ℝ ![(e₁, 0), (0, g)]
  have hBK : D ∘ₗ K = B := b₂.ext fun i ↦ by
    fin_cases i <;> simp [B, K]
  refine PreservesOrientation.of_comp_right (A := K) ?_
    (hBK.symm ▸ (SignedSubmanifold.preservesOrientation_signedOrientation_iff (s := s)
        (t := t) B).2 h)
  set b := b₂.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1) × G) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_prod, hG, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hframe : frameMap K hfin b = prodFrame (fun _ ↦ e₁) (fun _ ↦ g) := by
    funext i
    obtain ⟨j, rfl⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 1)) G).surjective i
    have hb : ∀ k, K (b k) = ![(e₁, (0 : G)), (0, g)] (Fin.cast finrank_euclideanSpace_fin k) :=
      fun k ↦ by simp [K, b]
    rw [frameMap, hb, prodFrame, Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with j | j
    · have hj : (j : ℕ) = 0 := by
        have hlt := Nat.lt_of_lt_of_eq j.isLt (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
        omega
      have : Fin.cast finrank_euclideanSpace_fin (Fin.cast hfin
          (prodFrameEquiv (EuclideanSpace ℝ (Fin 1)) G (.inl j))) = (0 : Fin 2) :=
        Fin.ext (by simp [prodFrameEquiv, hj])
      rw [this]
      rfl
    · have hj : (j : ℕ) = 0 := by
        have := j.isLt
        omega
      have : Fin.cast finrank_euclideanSpace_fin (Fin.cast hfin
          (prodFrameEquiv (EuclideanSpace ℝ (Fin 1)) G (.inr j))) = (1 : Fin 2) :=
        Fin.ext (by simp [prodFrameEquiv, hj])
      rw [this]
      rfl
  have hb₁ : IsPositiveFrame (euclideanOrientation 1) fun _ ↦ e₁ := by
    have he : ⇑((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) = fun _ ↦ e₁ := funext fun i ↦ by
      simp only [Basis.reindex_apply, OrthonormalBasis.coe_toBasis]
      exact congrArg _ (Subsingleton.elim _ _)
    rw [← he]
    exact isPositiveFrame_orientation_self _
  have key : PreservesOrientation K (euclideanOrientation 2)
      (prodOrientation (euclideanOrientation 1) o) := by
    have hpos := (isPositiveFrame_prodOrientation_iff (euclideanOrientation 1) o _ _).2
      (.inl ⟨hb₁, hg⟩)
    rw [← hframe] at hpos
    obtain ⟨f, hf, hfo, hfv⟩ := hpos
    rw [← hfo, euclideanOrientation, Basis.orientation,
      preservesOrientation_rayOfNeZero_iff _ hf hfin b]
    exact mul_pos (by rw [b.det_self]; exact one_pos) hfv
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [SignedSubmanifold.signedOrientation] using key
  · have := preservesOrientation_neg_iff.2 key
    rw [← prodOrientation_neg_left] at this
    simpa [SignedSubmanifold.signedOrientation] using this

namespace SignedSubmanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : Type*} [InvolutiveNeg ε]
  {P : SignedSubmanifold ε 2 (ℝ × V)} {Q : SignedSubmanifold ε 1 V} {U : Set ℝ}

open scoped Classical in
/-- The point of the surface over a point of the curve at a height in `U`; at other heights the
height `s₀` is used. -/
def endPoint (h : AgreeOn (U ×ˢ univ) P Q.cylinder) (s₀ : U) (p : Q.Space × ℝ) : P.Space :=
  if hp : p.2 ∈ U then P.point (p.2, Q.incl p.1) ((h _ ⟨hp, trivial⟩).1.2 ⟨trivial, Q.incl_mem p.1⟩)
  else P.point (s₀, Q.incl p.1) ((h _ ⟨s₀.2, trivial⟩).1.2 ⟨trivial, Q.incl_mem p.1⟩)

variable (h : AgreeOn (U ×ˢ univ) P Q.cylinder) (s₀ : U)

theorem incl_endPoint {p : Q.Space × ℝ} (hp : p.2 ∈ U) :
    P.incl (endPoint h s₀ p) = (p.2, Q.incl p.1) := by
  rw [endPoint, dif_pos hp, incl_point]

theorem incl_endPoint_eventuallyEq (hU : IsOpen U) {p : Q.Space × ℝ} (hp : p.2 ∈ U) :
    P.incl ∘ endPoint h s₀ =ᶠ[𝓝 p] fun q ↦ (q.2, Q.incl q.1) :=
  mem_of_superset ((hU.preimage continuous_snd).mem_nhds hp) fun _ hq ↦ incl_endPoint h s₀ hq

theorem contMDiffAt_endPoint (hU : IsOpen U) {p : Q.Space × ℝ} (hp : p.2 ∈ U) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (endPoint h s₀) p :=
  P.contMDiffAt_of_incl ((contMDiffAt_snd.prodMk_space
    ((Q.contMDiff_incl _).comp p contMDiffAt_fst)).congr_of_eventuallyEq
      (incl_endPoint_eventuallyEq h s₀ hU hp))

theorem tangentMap_differential_endPoint (hU : IsOpen U) {p : Q.Space × ℝ} (hp : p.2 ∈ U)
    (v : EuclideanSpace ℝ (Fin 1)) (w : ℝ) :
    P.tangentMap (endPoint h s₀ p)
      (differential ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (endPoint h s₀) p (v, w)) =
        (w, Q.tangentMap p.1 v) := by
  have h1 : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × V)
      (ContinuousLinearMap.inl ℝ ℝ V ∘ Prod.snd) p
      ((ContinuousLinearMap.inl ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ _ ℝ)) :=
    (ContinuousLinearMap.inl ℝ ℝ V).hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_snd p)
  have h2 : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × V)
      ((ContinuousLinearMap.inr ℝ ℝ V ∘ Q.incl) ∘ Prod.fst) p
      (((ContinuousLinearMap.inr ℝ ℝ V).comp (Q.tangentMap p.1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) :=
    ((ContinuousLinearMap.inr ℝ ℝ V).hasFDerivAt.hasMFDerivAt.comp p.1
      ((Q.contMDiff_incl p.1).mdifferentiableAt (by simp)).hasMFDerivAt).comp p (hasMFDerivAt_fst p)
  have he : P.incl ∘ endPoint h s₀ =ᶠ[𝓝 p] (ContinuousLinearMap.inl ℝ ℝ V ∘ Prod.snd) +
      ((ContinuousLinearMap.inr ℝ ℝ V ∘ Q.incl) ∘ Prod.fst) :=
    (incl_endPoint_eventuallyEq h s₀ hU hp).trans (.of_forall fun q ↦ by simp)
  have h3 := ((h1.add h2).congr_of_eventuallyEq he).mfderiv
  rw [mfderiv_comp p ((P.contMDiff_incl _).mdifferentiableAt (by simp))
    ((contMDiffAt_endPoint h s₀ hU hp).mdifferentiableAt (by simp))] at h3
  exact (DFunLike.congr_fun h3 (v, w)).trans (by
    show ((w, (0 : V)) + ((0 : ℝ), Q.tangentMap p.1 v)) = _
    simp)

theorem bijective_differential_endPoint (hU : IsOpen U) {p : Q.Space × ℝ} (hp : p.2 ∈ U) :
    Bijective (differential ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (endPoint h s₀) p) := by
  have hinj : Injective (differential ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (endPoint h s₀) p).toLinearMap := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ he
    have := congrArg (P.tangentMap (endPoint h s₀ p)) he
    simp only [ContinuousLinearMap.coe_coe, tangentMap_differential_endPoint h s₀ hU hp,
      Prod.mk.injEq] at this
    exact Prod.ext (Q.injective_tangentMap _ this.2) this.1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).1 hinj⟩

theorem isLocalDiffeomorphAt_endPoint (hU : IsOpen U) {p : Q.Space × ℝ} (hp : p.2 ∈ U) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (endPoint h s₀) p :=
  isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint BoundarylessManifold.isInteriorPoint
    ((hU.preimage continuous_snd).mem_nhds hp)
    (fun _ hq ↦ (contMDiffAt_endPoint h s₀ hU hq).contMDiffWithinAt)
    (bijective_differential_endPoint h s₀ hU hp)

/-- The parametrisation of the cylindrical part reverses orientation, the curve coming first. -/
theorem preservesOrientation_endPoint {P : SignedSubmanifold ℤˣ 2 (ℝ × V)}
    {Q : SignedSubmanifold ℤˣ 1 V} (h : AgreeOn (U ×ˢ univ) P Q.cylinder) (s₀ : U)
    (hU : IsOpen U) {p : Q.Space × ℝ} (hp : p.2 ∈ U) :
    PreservesOrientation
      (differential ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (endPoint h s₀) p).toLinearMap
      ((Q.orientation.prod ManifoldOrientation.real).orient p)
      ((-P.orientation).orient (endPoint h s₀ p)) := by
  rw [ManifoldOrientation.neg_orient, orientation_orient, neg_signedOrientation,
    ManifoldOrientation.prod_orient, orientation_orient]
  refine preservesOrientation_prod_signedOrientation (finrank_self ℝ) (o := realOrientation)
    (g := 1) ?_ _ ?_
  · have he : ⇑((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)) =
        fun _ ↦ (1 : ℝ) := funext fun i ↦ by simp
    rw [← he]
    exact isPositiveFrame_orientation_self _
  set D := (differential ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (endPoint h s₀) p).toLinearMap
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0 with he₁
  set B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ ![D (e₁, 0), D (0, (1 : ℝ))]
  have hne : LinearMap.det B ≠ 0 := by
    refine fun h0 ↦ ?_
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hv' : D (v 0 • e₁, v 1) = 0 := by
      have hcomb : D (v 0 • e₁, v 1) = v 0 • D (e₁, 0) + v 1 • D (0, (1 : ℝ)) := by
        rw [← D.map_smul, ← D.map_smul, ← D.map_add]
        simp
      rw [hcomb, ← LinearMap.mem_ker.1 hv]
      simp [B, Basis.constr_apply_fintype, Fin.sum_univ_two]
    have h0' := (bijective_differential_endPoint h s₀ hU hp).1
      (hv'.trans (map_zero D).symm : D (v 0 • e₁, v 1) = D 0)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0'
    refine hv0 (PiLp.ext fun i ↦ ?_)
    fin_cases i
    · have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0'.1
      simpa [e₁] using this
    · simpa using h0'.2
  have hsign := P.hasSign_tangentMap_comp (endPoint h s₀ p) B hne
  have hframe : (fun i ↦ P.tangentMap (endPoint h s₀ p)
      (B (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      frameComb !![0, 1; 1, 0] (cylinderFrame (Q.stdFrame p.1)) := by
    funext i
    rw [← OrthonormalBasis.coe_toBasis, Basis.constr_basis]
    fin_cases i <;>
      simp [frameComb, Fin.sum_univ_two, cylinderFrame, D, stdFrame, e₁,
        tangentMap_differential_endPoint h s₀ hU hp]
  have hcyl : P.HasSign (P.incl (endPoint h s₀ p))
      (frameComb !![0, 1; 1, 0] (cylinderFrame (Q.stdFrame p.1))) (-Q.frameSign p.1) := by
    rw [incl_endPoint h s₀ hp]
    refine P.hasSign_of_det_neg ?_ (by simp [Matrix.det_fin_two])
    exact ((h _ ⟨hp, trivial⟩).2 _ _).2 (Q.hasSign_cylinderFrame (Q.hasSign_stdFrame p.1) p.2)
  rw [hframe] at hsign
  have hu := hasSign_unique hcyl hsign
  rcases hne.lt_or_gt with hn | hn
  · rw [if_neg hn.not_gt, neg_inj] at hu
    exact .inr ⟨hn, by rw [hu, neg_neg]⟩
  · rw [if_pos hn] at hu
    exact .inl ⟨hn, by rw [← hu, neg_neg]⟩

end SignedSubmanifold

end Canon
