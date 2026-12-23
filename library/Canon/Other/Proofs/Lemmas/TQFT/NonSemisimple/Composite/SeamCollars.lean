import Canon.Other.Proofs.Lemmas.Manifold.FieldAlongCurve
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedHalves
import Canon.Other.Proofs.Lemmas.Manifold.SeamBicollar
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GluingClass

/-!
# Collars on the two sides of the seam of a gluing

In a decorated cobordism glued from two, the halves have collars of their common surface that make
up one smooth bicollar of the seam, and the lines of the collars over the marked points run in the
graphs. No collar of the halves need be adapted: the bicollar is built along the strands.

## Main results

* `Canon.DecoratedCobordism.exists_seamCollars`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r} {M₁ : DecoratedCobordism S T}
  {M₂ : DecoratedCobordism T U} {N : DecoratedCobordism S U} {j₁ : M₁.Carrier → N.Carrier}
  {j₂ : M₂.Carrier → N.Carrier}

/-- A marked point of the middle surface is crossed by a strand of the glued graph, transversally
and away from the ends of the strand. -/
private lemma exists_crossing (hj₁ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₁)
    (hd₁ : ∀ x, Injective (differential (collarModel 2) (collarModel 2) j₁ x))
    (hi₁ : Injective j₁) (hi₂ : Injective j₂)
    (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
    (hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y))
    (hin : ∀ x, j₁ (M₁.bordism.inFace x) = N.bordism.inFace x)
    (hout : ∀ z, j₂ (M₂.bordism.outFace z) = N.bordism.outFace z)
    (hcp : N.graph.couponsAlong id = M₁.graph.couponsAlong j₁ ∪ M₂.graph.couponsAlong j₂)
    (hstr : M₁.graph.strandsAlong (collarModel 2) j₁ univ ⊆
      N.graph.strandsAlong (collarModel 2) id univ) (j : Fin T.numPoints) :
    ∃ (e : N.graph.Strand) (t₀ : ℝ), N.graph.domain e ∈ 𝓝 t₀ ∧
      N.graph.curve e t₀ = j₁ (M₁.bordism.outFace (T.point j).proj) ∧
      N.graph.velocity e t₀ ∉ range (differential (𝓡 2) (collarModel 2)
        (fun y ↦ j₁ (M₁.bordism.outFace y)) (T.point j).proj) := by
  obtain ⟨i, b, e₁, hfree, -, hp, hvel, -, -⟩ := M₁.hasGraphEnds.marked j
  obtain ⟨i₂, b₂, e₂, hfree₂, -, hp₂, -⟩ := M₂.hasGraphEnds_reverse.marked j
  obtain ⟨e, t₀, ht₀, hcur, -, -, ρ, hρ, hv⟩ := EmbeddedRibbonGraph.exists_of_strandsAlong_subset
    hstr (a := Sum.inr i) (s := ((b : ℕ) : ℝ)) (arcEnd_mem_Icc b)
  have hcur' : N.graph.curve e t₀ = j₁ (M₁.bordism.outFace (T.point j).proj) :=
    hcur.trans (congrArg j₁ hp)
  refine ⟨e, t₀, ?_, hcur', ?_⟩
  · rcases e with k | k
    · exact univ_mem
    by_contra hnot
    obtain ⟨b', hb'⟩ : ∃ b' : Fin 2, t₀ = ((b' : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le ht₀.1 with h | h
      · exact ⟨0, by simp [← h]⟩
      rcases eq_or_lt_of_le ht₀.2 with h' | h'
      · exact ⟨1, by simp [h']⟩
      exact absurd (Icc_mem_nhds h h') hnot
    subst hb'
    rcases hend : N.graph.endpoint (k, b') with ⟨c, p⟩ | f
    · obtain ⟨-, -, hat, -⟩ := N.graph.attached k b' c p hend
      have hpm := (N.graph.label c).portPoint_mem p
      have hat' : N.graph.coupon c ((N.graph.label c).portPoint p) =
          j₁ (M₁.bordism.outFace (T.point j).proj) := hat.symm.trans hcur'
      rcases hcp.subset ⟨c, rfl⟩ with ⟨c', hc'⟩ | ⟨c', hc'⟩
      · have h := (congrFun (congrArg Prod.snd hc') ⟨_, hpm⟩).trans hat'
        exact M₁.graph.end_notMem_coupon i b e₁ hfree c'
          ⟨_, hpm, (hi₁ h).trans hp.symm⟩
      · have h := ((congrFun (congrArg Prod.snd hc') ⟨_, hpm⟩).trans hat').trans (hface _)
        exact M₂.graph.end_notMem_coupon i₂ b₂ e₂ hfree₂ c'
          ⟨_, hpm, (hi₂ h).trans hp₂.symm⟩
    · have hbd : N.graph.curve (Sum.inr k) ((b' : ℕ) : ℝ) ∈
          (collarModel 2).boundary N.Carrier := N.free_mem_boundary hend
      rw [hcur'] at hbd
      rcases N.bordism.boundary_eq.subset hbd with ⟨⟨x, z⟩, hz, hx⟩ | ⟨⟨x, z⟩, hz, hx⟩ <;>
        cases hz
      · exact M₁.bordism.inFace_ne_outFace x _ (hi₁ ((hin x).trans hx))
      · obtain ⟨y, -, hy⟩ := eq_faces_of_eq hi₁ hi₂ hn hface (hx.symm.trans (hout x).symm)
        exact M₂.bordism.inFace_ne_outFace y x hy.symm
  · rintro ⟨u, hu⟩
    refine hvel ⟨ρ⁻¹ • u, hd₁ (M₁.bordism.outFace (T.point j).proj) ?_⟩
    have hof : ContMDiff (𝓡 2) (collarModel 2) ∞ M₁.bordism.outFace :=
      M₁.bordism.isLocalDiffeomorph_outCollar.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const)
    have hcomp := differential_comp (I := 𝓡 2) (J := collarModel 2) (K := collarModel 2)
      (f := M₁.bordism.outFace) (g := j₁) (x := (T.point j).proj)
      (hj₁.mdifferentiableAt (by simp))
      (hof.mdifferentiableAt (by simp))
    have hv' : N.graph.velocity e t₀ = ρ • differential (collarModel 2) (collarModel 2) j₁
        (M₁.bordism.outFace (T.point j).proj)
        (M₁.graph.velocity (Sum.inr i) ((b : ℕ) : ℝ)) :=
      hv.trans (by rw [show M₁.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) = _ from hp])
    rw [map_smul, map_smul]
    show ρ⁻¹ • (differential (collarModel 2) (collarModel 2) j₁ _).comp
      (differential (𝓡 2) (collarModel 2) M₁.bordism.outFace _) u = _
    rw [← hcomp]
    exact (congrArg (ρ⁻¹ • ·) (hu.trans hv')).trans (inv_smul_smul₀ hρ.ne' _)

/-- A gluing has collars of the middle surface in its halves that make up one smooth bicollar of
the seam and follow the graphs over the marked points. -/
theorem exists_seamCollars (hj₁ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₁)
    (hd₁ : ∀ x, Injective (differential (collarModel 2) (collarModel 2) j₁ x))
    (hj₂ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₂)
    (hd₂ : ∀ x, Injective (differential (collarModel 2) (collarModel 2) j₂ x))
    (hi₁ : Injective j₁) (hi₂ : Injective j₂)
    (hn : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary)
    (hface : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y))
    (hin : ∀ x, j₁ (M₁.bordism.inFace x) = N.bordism.inFace x)
    (hout : ∀ z, j₂ (M₂.bordism.outFace z) = N.bordism.outFace z)
    (himg : N.graph.image = j₁ '' M₁.graph.image ∪ j₂ '' M₂.graph.image)
    (hcp : N.graph.couponsAlong id = M₁.graph.couponsAlong j₁ ∪ M₂.graph.couponsAlong j₂)
    (hstr : M₁.graph.strandsAlong (collarModel 2) j₁ univ ⊆
      N.graph.strandsAlong (collarModel 2) id univ) :
    ∃ (c₁ : T.surface.Collar → M₁.Carrier) (c₂ : T.surface.Collar → M₂.Carrier)
      (σ : T.surface.carrier × ℝ → N.Carrier),
      (ContMDiff (collarModel 2) (collarModel 2) ∞ c₁ ∧
        (∀ y, Injective (differential (collarModel 2) (collarModel 2) c₁ (y, 0))) ∧
        (∀ y, c₁ (y, 0) = M₁.bordism.outFace y) ∧
        ∀ j, ∀ᶠ z in 𝓝 0, c₁ ((T.point j).proj, z) ∈ M₁.graph.image) ∧
      (ContMDiff (collarModel 2) (collarModel 2) ∞ c₂ ∧
        (∀ y, Injective (differential (collarModel 2) (collarModel 2) c₂ (y, 0))) ∧
        (∀ y, c₂ (y, 0) = M₂.bordism.inFace y) ∧
        ∀ j, ∀ᶠ z in 𝓝 0, c₂ ((T.point j).proj, z) ∈ M₂.graph.image) ∧
      ∃ a > 0, InjOn σ {q | |q.2| < a} ∧
        (∀ q : T.surface.carrier × ℝ, |q.2| < a →
          IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ σ q) ∧
        ∀ q : T.surface.Collar, halfLineCoord q.2 < a →
          j₁ (c₁ q) = σ (q.1, -halfLineCoord q.2) ∧ j₂ (c₂ q) = σ (q.1, halfLineCoord q.2) := by
  classical
  set E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
  obtain ⟨X, _, _, _, _, ι, hι, hιe, hιr⟩ := exists_interiorManifold (collarModel 2) N.Carrier
  have hdι : ∀ x, Bijective (differential 𝓘(ℝ, E) (collarModel 2) ι x) := fun x ↦
    bijective_differential (hι x) (by simp)
  -- the two collars of the bordisms avoid the boundary
  have hlift : ∀ m, m ∉ range N.bordism.inFace → m ∉ range N.bordism.outFace → m ∈ range ι := by
    intro m hi ho
    rw [hιr, ← ModelWithCorners.compl_boundary]
    intro hm
    rcases N.bordism.boundary_eq.subset hm with ⟨⟨x, z⟩, hz, hx⟩ | ⟨⟨x, z⟩, hz, hx⟩ <;> cases hz
    exacts [hi ⟨x, hx⟩, ho ⟨x, hx⟩]
  have hk₁mem : ∀ q, j₁ (M₁.bordism.outCollar q) ∈ range ι := fun q ↦ by
    refine hlift _ (fun ⟨x, hx⟩ ↦ ?_) fun ⟨z, hz⟩ ↦ ?_
    · exact disjoint_left.1 M₁.bordism.disjoint_collars ⟨(x, 0), rfl⟩
        ⟨q, hi₁ (hx.symm.trans (hin x).symm)⟩
    · obtain ⟨y, -, hy⟩ := eq_faces_of_eq hi₁ hi₂ hn hface (hz.symm.trans (hout z).symm)
      exact M₂.bordism.inFace_ne_outFace y z hy.symm
  have hk₂mem : ∀ q, j₂ (M₂.bordism.inCollar q) ∈ range ι := fun q ↦ by
    refine hlift _ (fun ⟨x, hx⟩ ↦ ?_) fun ⟨z, hz⟩ ↦ ?_
    · obtain ⟨y, hy, -⟩ := eq_faces_of_eq hi₁ hi₂ hn hface ((hin x).trans hx)
      exact M₁.bordism.inFace_ne_outFace x y hy
    · exact disjoint_left.1 M₂.bordism.disjoint_collars ⟨q, rfl⟩
        ⟨(z, 0), hi₂ ((hout z).trans hz)⟩
  choose k₁ hk₁ using hk₁mem
  choose k₂ hk₂ using hk₂mem
  have hk₁' : ι ∘ k₁ = j₁ ∘ M₁.bordism.outCollar := funext hk₁
  have hk₂' : ι ∘ k₂ = j₂ ∘ M₂.bordism.inCollar := funext hk₂
  have hk₁s : ContMDiff (collarModel 2) 𝓘(ℝ, E) ∞ k₁ := contMDiff_of_comp_isOpenEmbedding hι hιe
    (hk₁' ▸ hj₁.comp M₁.bordism.isLocalDiffeomorph_outCollar.contMDiff)
  have hk₂s : ContMDiff (collarModel 2) 𝓘(ℝ, E) ∞ k₂ := contMDiff_of_comp_isOpenEmbedding hι hιe
    (hk₂' ▸ hj₂.comp M₂.bordism.isLocalDiffeomorph_inCollar.contMDiff)
  have hchain₁ : ∀ q v, differential 𝓘(ℝ, E) (collarModel 2) ι (k₁ q)
      (differential (collarModel 2) 𝓘(ℝ, E) k₁ q v) =
        differential (collarModel 2) (collarModel 2) j₁ (M₁.bordism.outCollar q)
          (differential (collarModel 2) (collarModel 2) M₁.bordism.outCollar q v) := fun q v ↦ by
    have h := differential_comp (I := collarModel 2) (K := collarModel 2)
      (hι.mdifferentiable (by simp) (k₁ q)) (hk₁s.mdifferentiableAt (by simp) (x := q))
    rw [hk₁', differential_comp (hj₁.mdifferentiableAt (by simp))
      (M₁.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) q)] at h
    exact (DFunLike.congr_fun h v).symm
  have hchain₂ : ∀ q v, differential 𝓘(ℝ, E) (collarModel 2) ι (k₂ q)
      (differential (collarModel 2) 𝓘(ℝ, E) k₂ q v) =
        differential (collarModel 2) (collarModel 2) j₂ (M₂.bordism.inCollar q)
          (differential (collarModel 2) (collarModel 2) M₂.bordism.inCollar q v) := fun q v ↦ by
    have h := differential_comp (I := collarModel 2) (K := collarModel 2)
      (hι.mdifferentiable (by simp) (k₂ q)) (hk₂s.mdifferentiableAt (by simp) (x := q))
    rw [hk₂', differential_comp (hj₂.mdifferentiableAt (by simp))
      (M₂.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) q)] at h
    exact (DFunLike.congr_fun h v).symm
  have hk₁d : ∀ q, Injective (differential (collarModel 2) 𝓘(ℝ, E) k₁ q) := fun q v w h ↦
    (bijective_differential (M₁.bordism.isLocalDiffeomorph_outCollar q) (by simp)).1 <| hd₁ _ <| by
      rw [← hchain₁ q v, h, hchain₁ q w]
  have hk₂d : ∀ q, Injective (differential (collarModel 2) 𝓘(ℝ, E) k₂ q) := fun q v w h ↦
    (bijective_differential (M₂.bordism.isLocalDiffeomorph_inCollar q) (by simp)).1 <| hd₂ _ <| by
      rw [← hchain₂ q v, h, hchain₂ q w]
  have hface' : ∀ y, k₁ (y, 0) = k₂ (y, 0) := fun y ↦
    hιe.injective ((hk₁ _).trans ((hface y).trans (hk₂ _).symm))
  have hmeet : ∀ q q', k₁ q = k₂ q' → q.2 = 0 := fun q q' h ↦ by
    obtain ⟨y, hy, -⟩ := eq_faces_of_eq hi₁ hi₂ hn hface
      ((hk₁ q).symm.trans ((congrArg ι h).trans (hk₂ q')))
    exact congrArg Prod.snd (M₁.bordism.isOpenEmbedding_outCollar.injective hy)
  -- the strands through the marked points as integral curves
  have hline : ∀ j, ∃ (W : Set X) (Y : (x : X) → TangentSpace 𝓘(ℝ, E) x) (γ : ℝ → X),
      IsOpen W ∧ k₂ ((T.point j).proj, 0) ∈ W ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) X)) W ∧
      IsMIntegralCurveAt γ Y 0 ∧ γ 0 = k₂ ((T.point j).proj, 0) ∧
      (∃ w : E, 0 < w.2 0 ∧ (Y (k₂ ((T.point j).proj, 0)) : E) =
        differential (collarModel 2) 𝓘(ℝ, E) k₂ ((T.point j).proj, 0) w) ∧
      ∀ᶠ t in 𝓝 0, ι (γ t) ∈ N.graph.image := by
    intro j
    obtain ⟨e, t₀, hdom, hcur, hvel⟩ :=
      exists_crossing hj₁ hd₁ hi₁ hi₂ hn hface hin hout hcp hstr j
    set x₀ := k₂ ((T.point j).proj, 0)
    have hx₀ : ι x₀ = N.graph.curve e t₀ := (hk₂ _).trans ((hface _).symm.trans hcur.symm)
    -- the velocity in the coordinates of the second collar
    obtain ⟨w₀, hw₀⟩ := ((LinearMap.injective_iff_surjective (f := ((differential 𝓘(ℝ, E)
      (collarModel 2) ι x₀).comp (differential (collarModel 2) 𝓘(ℝ, E) k₂
        ((T.point j).proj, 0))).toLinearMap)).1 ((hdι x₀).1.comp (hk₂d _)))
      (N.graph.velocity e t₀)
    have hw₀' : w₀.2 0 ≠ 0 := fun h0 ↦ by
      refine hvel ⟨w₀.1, ?_⟩
      have hw : w₀ = (w₀.1, (0 : EuclideanSpace ℝ (Fin 1))) := by
        refine Prod.ext rfl (PiLp.ext fun i ↦ ?_)
        rw [Subsingleton.elim i 0]
        exact h0
      rw [← hw₀, hw]
      have hs : MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) (collarModel 2) (ι ∘ k₂)
          ((T.point j).proj, (0 : EuclideanHalfSpace 1)) :=
        (hι.contMDiff.comp hk₂s).mdifferentiableAt (by simp)
      have h1 := (hs.hasMFDerivAt.comp (T.point j).proj
        ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) _))).mfderiv
      have h2 : (ι ∘ k₂) ∘ (fun y ↦ (id y, (0 : EuclideanHalfSpace 1))) =
          fun y ↦ j₁ (M₁.bordism.outFace y) := funext fun y ↦ (hk₂ _).trans (hface y).symm
      rw [h2] at h1
      refine (DFunLike.congr_fun h1 w₀.1).trans ?_
      exact DFunLike.congr_fun (differential_comp (I := collarModel 2)
        (hι.mdifferentiable (by simp) _) (hk₂s.mdifferentiableAt (by simp)))
          ((w₀.1, (0 : EuclideanSpace ℝ (Fin 1))) : E)
    set s : ℝ := if 0 < w₀.2 0 then 1 else -1
    have hss : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
    have hspos : 0 < s * w₀.2 0 := by
      simp only [s]
      split_ifs with h
      · simpa using h
      · simpa using lt_of_le_of_ne (not_lt.1 h) hw₀'
    -- the curve, read in the interior
    obtain ⟨L, N', hN', hmem, hL, hLc, -⟩ :=
      N.graph.exists_localParameter e (mem_of_mem_nhds hdom)
    have : Nonempty X := ⟨x₀⟩
    have hat : Continuous fun t ↦ t₀ + s * t := by fun_prop
    set γ : ℝ → X := fun t ↦ invFun ι (N.graph.curve e (t₀ + s * t))
    set J₀ := (fun t ↦ t₀ + s * t) ⁻¹' interior (N.graph.domain e)
    have hJ₀ : IsOpen J₀ := isOpen_interior.preimage hat
    have hγ₀ : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (fun t ↦ N.graph.curve e (t₀ + s * t)) J₀ :=
      ((N.graph.contMDiffOn_curve e).mono interior_subset).comp
        (contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiffOn
        fun t ht ↦ ht
    set J := J₀ ∩ (fun t ↦ N.graph.curve e (t₀ + s * t)) ⁻¹' range ι
    have hJ : IsOpen J := hγ₀.continuousOn.isOpen_inter_preimage hJ₀ hιe.isOpen_range
    have hγι : ∀ t ∈ J, ι (γ t) = N.graph.curve e (t₀ + s * t) := fun t ht ↦ invFun_eq ht.2
    have hJ0 : (0 : ℝ) ∈ J := ⟨by simpa [J₀] using mem_interior_iff_mem_nhds.2 hdom,
      by simpa using ⟨x₀, hx₀⟩⟩
    have hγ0 : γ 0 = x₀ := hιe.injective ((hγι 0 hJ0).trans (by simpa using hx₀.symm))
    have hγs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ J := fun t ht ↦ by
      have hev : (fun t ↦ N.graph.curve e (t₀ + s * t)) =ᶠ[𝓝 t] ι ∘ γ :=
        eventually_of_mem (hJ.mem_nhds ht) fun u hu ↦ (hγι u hu).symm
      have hsm := ((hγ₀.contMDiffAt (hJ₀.mem_nhds ht.1)).congr_of_eventuallyEq hev.symm)
      exact ((hι _).contMDiffAt_of_comp_o
        (hιe.isEmbedding.isInducing.continuousAt_iff.2 hsm.continuousAt) hsm).contMDiffWithinAt
    obtain ⟨W, Y, hW, hW0, hY, hint⟩ := exists_field_along hJ hJ0 hγs
      (L := fun x ↦ s * (L (ι x) - t₀)) (hN'.preimage hιe.continuous)
      (show ι (γ 0) ∈ N' by rw [hγ0, hx₀]; exact hmem)
      ((contMDiff_iff_contDiff.2 (contDiff_const.mul (contDiff_id.sub contDiff_const)) :
        ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun u : ℝ ↦ s * (u - t₀)).comp_contMDiffOn
          (hL.comp hι.contMDiff.contMDiffOn fun x hx ↦ hx))
      (by
        rw [nhdsWithin_eq_nhds.2 hdom] at hLc
        have ht : Tendsto (fun t ↦ t₀ + s * t) (𝓝 0) (𝓝 t₀) := by
          simpa using hat.tendsto 0
        filter_upwards [hJ.mem_nhds hJ0, ht.eventually hLc] with t ht hLt
        rw [hγι t ht, hLt]
        linear_combination t * hss)
    refine ⟨W, Y, γ, hW, hγ0 ▸ hW0, hY, hint, hγ0, ⟨s • w₀, hspos, (hdι x₀).1 ?_⟩, ?_⟩
    · have hd := hint.self_of_nhds
      have hc := ((hι (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hd
      have hin' : t₀ ∈ interior (N.graph.domain e) := mem_interior_iff_mem_nhds.2 hdom
      have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t ↦ t₀ + s * t) (0 : ℝ)
          ((1 : ℝ →L[ℝ] ℝ).smulRight s) :=
        (((hasDerivAt_id (0 : ℝ)).const_mul s).const_add t₀ |>.congr_deriv (mul_one s)
          ).hasFDerivAt.hasMFDerivAt
      have hd₀ : MDifferentiableAt 𝓘(ℝ) (collarModel 2) (N.graph.curve e) t₀ :=
        ((N.graph.contMDiffOn_curve e).contMDiffAt hdom).mdifferentiableAt (by simp)
      have hd₀' : MDifferentiableAt 𝓘(ℝ) (collarModel 2) (N.graph.curve e) (t₀ + s * (0 : ℝ)) := by
        simpa using hd₀
      have hc' := hd₀'.hasMFDerivAt.comp (0 : ℝ) hl
      have hev : ι ∘ γ =ᶠ[𝓝 0] N.graph.curve e ∘ fun t ↦ t₀ + s * t :=
        eventually_of_mem (hJ.mem_nhds hJ0) fun u hu ↦ hγι u hu
      have heq := DFunLike.congr_fun
        (hasMFDerivAt_unique (hc.congr_of_eventuallyEq hev.symm) hc') (1 : ℝ)
      rw [← hγ0]
      calc differential 𝓘(ℝ, E) (collarModel 2) ι (γ 0) (Y (γ 0))
          = differential 𝓘(ℝ, E) (collarModel 2) ι (γ 0) ((1 : ℝ) • Y (γ 0)) := by rw [one_smul]
        _ = differential 𝓘(ℝ) (collarModel 2) (N.graph.curve e) t₀ ((1 : ℝ) • s) := by
            refine heq.trans ?_
            show differential 𝓘(ℝ) (collarModel 2) (N.graph.curve e) (t₀ + s * (0 : ℝ)) _ = _
            rw [mul_zero, add_zero]
            rfl
        _ = s • N.graph.velocity e t₀ := by
            rw [one_smul, EmbeddedRibbonGraph.velocity, mfderivWithin_of_mem_nhds hdom]
            conv_lhs => rw [← mul_one s]
            exact (differential 𝓘(ℝ) (collarModel 2) (N.graph.curve e) t₀).map_smul s (1 : ℝ)
        _ = _ := by
            rw [← hw₀, hγ0, map_smul, map_smul]
            rfl
    · filter_upwards [hJ.mem_nhds hJ0] with t ht
      rw [hγι t ht]
      exact Or.inl (mem_iUnion.2 ⟨e, _, interior_subset ht.1, rfl⟩)
  choose W Y γ hW hpW hY hint hγ0 hpos himage using hline
  obtain ⟨σ, V, Φ₁, Φ₂, hV, hV₀, hσ, hinj, hbij, hΦ₁, hΦ₂, ⟨a, ha, hrel⟩, hσγ⟩ :=
    exists_seamBicollar (T := T.surface.carrier) (X := X) (by simp [E]) hk₁s (fun y ↦ hk₁d _)
      hk₂s (fun y ↦ hk₂d _) hface' hmeet
      (fun y y' h ↦ congrArg Prod.fst
        (M₂.bordism.isOpenEmbedding_inCollar.injective
          (hi₂ ((hk₂ _).symm.trans ((congrArg ι h).trans (hk₂ _))))))
      (p := fun j ↦ (T.point j).proj) T.injective_point hW hpW hY hpos hint hγ0
  have hVmem : ∀ q : T.surface.carrier × ℝ, |q.2| < a → q ∈ V := fun q hq ↦ by
    have hc : halfLineCoord (halfLineMk |q.2|) = |q.2| :=
      by simp
    obtain ⟨-, -, hneg, hposi⟩ := hrel (q.1, halfLineMk |q.2|) (hc.trans_le hq.le)
    rw [hc] at hneg hposi
    rcases abs_choice q.2 with h | h
    · rwa [h] at hposi
    · rwa [h, neg_neg] at hneg
  refine ⟨M₁.bordism.outCollar ∘ Φ₁, M₂.bordism.inCollar ∘ Φ₂, ι ∘ σ,
    ⟨M₁.bordism.isLocalDiffeomorph_outCollar.contMDiff.comp Φ₁.contMDiff, fun y ↦ ?_,
      fun y ↦ congrArg M₁.bordism.outCollar (hΦ₁ y), fun j ↦ ?_⟩,
    ⟨M₂.bordism.isLocalDiffeomorph_inCollar.contMDiff.comp Φ₂.contMDiff, fun y ↦ ?_,
      fun y ↦ congrArg M₂.bordism.inCollar (hΦ₂ y), fun j ↦ ?_⟩,
    a, ha, (hιe.injective.comp_injOn hinj).mono fun q hq ↦ hVmem q hq, fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩
  · exact (bijective_differential
      ((Φ₁.isLocalDiffeomorph _).comp (K := collarModel 2) (P := M₁.Carrier)
        (M₁.bordism.isLocalDiffeomorph_outCollar _))
        (by simp)).injective
  rotate_left
  · exact (bijective_differential
      ((Φ₂.isLocalDiffeomorph _).comp (K := collarModel 2) (P := M₂.Carrier)
        (M₂.bordism.isLocalDiffeomorph_inCollar _))
        (by simp)).injective
  rotate_left
  · have : Nonempty T.surface.carrier := ⟨q.1⟩
    exact (isLocalDiffeomorphAt_of_injOn hV hσ.contMDiffOn hinj hbij (hVmem q hq)).comp
      (K := collarModel 2) (P := N.Carrier) (hι _)
  · obtain ⟨h1, h2, -, -⟩ := hrel q hq.le
    exact ⟨(hk₁ _).symm.trans (congrArg ι h1), (hk₂ _).symm.trans (congrArg ι h2)⟩
  · have hh : Tendsto (fun z : EuclideanHalfSpace 1 ↦ -halfLineCoord z) (𝓝 0) (𝓝 0) := by
      exact continuous_halfLineCoord.neg.tendsto' 0 0 (by simp)
    filter_upwards [hh.eventually (hσγ j), hh.eventually (himage j),
      (continuous_halfLineCoord.tendsto (0 : EuclideanHalfSpace 1)).eventually
        (gt_mem_nhds (show halfLineCoord (0 : EuclideanHalfSpace 1) < a by simpa using ha))]
      with z hz hz' hza
    obtain ⟨h1, -⟩ := hrel ((T.point j).proj, z) hza.le
    rw [← apply_left_mem_iff hi₁ hi₂ hn hface, ← himg, comp_apply, ← hk₁, h1, hz]
    exact hz'
  · have hh : Tendsto (fun z : EuclideanHalfSpace 1 ↦ halfLineCoord z) (𝓝 0) (𝓝 0) := by
      simpa using continuous_halfLineCoord.tendsto (0 : EuclideanHalfSpace 1)
    filter_upwards [hh.eventually (hσγ j), hh.eventually (himage j),
      (continuous_halfLineCoord.tendsto (0 : EuclideanHalfSpace 1)).eventually
        (gt_mem_nhds (show halfLineCoord (0 : EuclideanHalfSpace 1) < a by simpa using ha))]
      with z hz hz' hza
    obtain ⟨-, h2, -⟩ := hrel ((T.point j).proj, z) hza.le
    rw [← apply_right_mem_iff hi₁ hi₂ hn hface, ← himg, comp_apply, ← hk₂, h2, hz]
    exact hz'

end Canon.DecoratedCobordism

end
