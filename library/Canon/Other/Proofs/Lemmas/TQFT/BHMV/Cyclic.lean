import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action

/-!
# The empty link is cyclic for the skeins of a boundary collar

A link of the standard handlebodies is isotopic, by raising it towards the tops of the
handlebodies, to a link outside a given compact set, so to a link inside the upper part of a
collar of their boundary. So the operators of skeins of the collar carry the vector of the empty
link onto every vector of the state space.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {genera : List ℕ}

/-- Raising a point of a handlebody towards its top by a fraction `r` of the way stays inside. -/
lemma standardHandlebodyUnion_raise_mem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandlebodyUnion genera) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    p + (r * (⌊p 2⌋ + 1 - p 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
      standardHandlebodyUnion genera := by
  obtain ⟨k, ha, hb, hc⟩ := mem_standardHandlebodyUnion.1 hp
  have hfl : ⌊p 2⌋ = 2 * (k : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hc.1, hc.2]
  have hpl : planeCoord (p + (r * (⌊p 2⌋ + 1 - p 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      = planeCoord p := by
    simp [planeCoord]
  refine mem_standardHandlebodyUnion.2 ⟨k, ?_, ?_, ?_⟩
  · rwa [hpl]
  · rwa [hpl]
  · have e : (p + (r * (⌊p 2⌋ + 1 - p 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 =
        p 2 + r * (2 * k + 1 - p 2) := by simp [hfl]
    rw [e, mem_Ioo]
    constructor <;> nlinarith [hc.1, hc.2]

/-- For a compact subset of the standard handlebodies, every link of them is isotopic to one that
misses it. -/
theorem exists_isIsotopic_disjoint_top {C : Set (standardHandlebodyUnion genera)}
    (hC : IsCompact C) (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    ∃ K' : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      K.IsIsotopic K' ∧ Disjoint K'.image C := by
  let U := standardHandlebodyUnion genera
  have hfrac : ∀ p : U, (p : EuclideanSpace ℝ (Fin 3)) 2 - ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ < 1 :=
    fun p => Int.fract_lt_one _
  have hfloor : ∀ p : U, ∀ᶠ q : U in nhds p,
      ⌊(q : EuclideanSpace ℝ (Fin 3)) 2⌋ = ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ := fun p => by
    obtain ⟨k, -, -, hc⟩ := mem_standardHandlebodyUnion.1 p.2
    have hopen : IsOpen {q : U | (q : EuclideanSpace ℝ (Fin 3)) 2 - 2 * k ∈ Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hc] with q hq
    have e : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 - 2 * k ∈ Ioo (0 : ℝ) 1 → ⌊x 2⌋ = 2 * (k : ℤ) :=
      fun x hx => by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hx.1, hx.2]
    rw [e _ hq, e _ hc]
  obtain ⟨m, hm1, hmC⟩ : ∃ m : ℝ, m < 1 ∧
      ∀ p ∈ C, (p : EuclideanSpace ℝ (Fin 3)) 2 - ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ ≤ m := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨0, zero_lt_one, by simp [h]⟩
    · have hcont : Continuous fun p : U =>
          (p : EuclideanSpace ℝ (Fin 3)) 2 - ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ := by
        refine continuous_iff_continuousAt.2 fun p => ?_
        refine ((show Continuous fun q : U => (q : EuclideanSpace ℝ (Fin 3)) 2 -
          ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ by fun_prop).continuousAt).congr ?_
        filter_upwards [hfloor p] with q hq
        rw [hq]
      obtain ⟨p, -, hp⟩ := hC.exists_isMaxOn h hcont.continuousOn
      exact ⟨_, hfrac p, fun q hq => hp hq⟩
  set b : ℝ := max m 0 with hb
  have hb0 : 0 ≤ b := le_max_right _ _
  have hb1 : b < 1 := max_lt hm1 zero_lt_one
  let c : ℝ := (1 + b) / 2
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by simp only [c]; linarith
  let r : ℝ → ℝ := fun s => Real.smoothTransition s * c
  have hr0 : ∀ s, 0 ≤ r s := fun s => mul_nonneg (Real.smoothTransition.nonneg s) hc0
  have hr1 : ∀ s, r s < 1 := fun s =>
    lt_of_le_of_lt (mul_le_of_le_one_left hc0 (Real.smoothTransition.le_one s)) hc1
  let G : ℤ → ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun n x =>
    x.2 + (r x.1 * (n + 1 - x.2 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let g : ℝ → U → U := fun s p =>
    ⟨G ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ (s, p),
      standardHandlebodyUnion_raise_mem p.2 (hr0 s) (hr1 s)⟩
  have hG : ∀ n, ContDiff ℝ ∞ (G n) := fun n =>
    contDiff_snd.add ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
      (contDiff_const.sub ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd))).smul contDiff_const)
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × U => g p.1 p.2 := by
    intro x
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ Set.univ x).1 ?_
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × U =>
        G ⌊(x.2 : EuclideanSpace ℝ (Fin 3)) 2⌋ (p.1, (p.2 : EuclideanSpace ℝ (Fin 3))) :=
      (hG _).contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))
    refine ((h1 x).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(continuous_snd.tendsto x).eventually (hfloor x.2)] with q hq
    show G _ (q.1, _) = G _ (q.1, _)
    rw [hq]
  have hval : ∀ s (p : U), (g s p : EuclideanSpace ℝ (Fin 3)) 2 =
      (p : EuclideanSpace ℝ (Fin 3)) 2 +
        r s * (⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ + 1 - (p : EuclideanSpace ℝ (Fin 3)) 2) :=
    fun s p => by simp [g, G, EuclideanSpace.single]
  have hgfl : ∀ s (p : U), ⌊(g s p : EuclideanSpace ℝ (Fin 3)) 2⌋ =
      ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ := fun s p => by
    rw [Int.floor_eq_iff, hval]
    have h1 := Int.floor_le ((p : EuclideanSpace ℝ (Fin 3)) 2)
    have h2 := Int.lt_floor_add_one ((p : EuclideanSpace ℝ (Fin 3)) 2)
    constructor <;> nlinarith [hr0 s, hr1 s]
  have hinj : ∀ s, Function.Injective (g s) := fun s p q hpq => by
    have he : (g s p : EuclideanSpace ℝ (Fin 3)) = g s q := congrArg Subtype.val hpq
    have hf : ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ = ⌊(q : EuclideanSpace ℝ (Fin 3)) 2⌋ := by
      rw [← hgfl s p, ← hgfl s q, hpq]
    have h2 : (p : EuclideanSpace ℝ (Fin 3)) 2 = (q : EuclideanSpace ℝ (Fin 3)) 2 := by
      have := hval s p
      rw [he, hval s q, hf] at this
      nlinarith [hr1 s]
    refine Subtype.ext ?_
    have he' : G ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ (s, p) =
      G ⌊(q : EuclideanSpace ℝ (Fin 3)) 2⌋ (s, q) := he
    simp only [G, h2] at he'
    exact add_right_cancel he'
  have himm : ∀ s p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (g s) p) := by
    intro s p
    set Gs : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      G ⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ (s, x)
    have hGs : ContDiff ℝ ∞ Gs := (hG _).comp (contDiff_const.prodMk contDiff_id)
    have hd : ∀ x, HasFDerivAt Gs (ContinuousLinearMap.id ℝ _ +
        (-r s • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x := fun x => by
      have h3 := (((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)).const_sub
          ((⌊(p : EuclideanSpace ℝ (Fin 3)) 2⌋ : ℝ) + 1)).const_mul (r s)
      refine ((hasFDerivAt_id x).add (h3.smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_fderiv ?_
      ext v i
      simp
    have hginj : Function.Injective (fderiv ℝ Gs p) := by
      rw [(hd _).fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
      simp [EuclideanSpace.single] at h2
      have hv2 : v 2 = 0 := by
        rcases mul_eq_zero.1 (show (1 - r s) * v 2 = 0 by linarith) with h | h
        · linarith [hr1 s]
        · exact h
      simpa [hv2] using hv
    have hgs : ContMDiff (𝓡 3) (𝓡 3) ∞ (g s) := hg.comp (contMDiff_const.prodMk contMDiff_id)
    have he : Subtype.val ∘ g s =ᶠ[nhds p] Gs ∘ Subtype.val := by
      filter_upwards [hfloor p] with q hq
      show G _ (s, _) = G _ (s, _)
      rw [hq]
    have h1 := mfderiv_comp p
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp) (x := g s p))
      (hgs.mdifferentiableAt (by simp)) (g := (Subtype.val : U → EuclideanSpace ℝ (Fin 3)))
    rw [he.mfderiv_eq, mfderiv_comp p (hGs.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h1
    intro v w hvw
    refine (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) U p).1 (hginj ?_)
    have hv := DFunLike.congr_fun h1 v
    have hw := DFunLike.congr_fun h1 w
    exact hv.trans ((congrArg _ hvw).trans hw.symm)
  have h0 : g 0 = id := by
    funext p
    refine Subtype.ext ?_
    simp [g, G, r, Real.smoothTransition.zero_of_nonpos le_rfl]
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (g 1) := hg.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨K.map h1 (hinj 1) (himm 1), ?_, ?_⟩
  · have := K.isotopyStep_map_family hg hinj himm h0 rfl contMDiff_id h1 Function.injective_id
      (hinj 1) (fun x => by rw [mfderiv_id]; exact Function.injective_id) (himm 1)
    rw [FramedLink.map_id_eq] at this
    exact .rel _ _ this
  · rw [FramedLink.image_map, Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ hp
    have h3 := hmC _ hp
    rw [hgfl 1 p, hval 1 p] at h3
    simp only [r, Real.smoothTransition.one_of_one_le le_rfl, one_mul, c] at h3
    have h4 := Int.lt_floor_add_one ((p : EuclideanSpace ℝ (Fin 3)) 2)
    have h5 := Int.floor_le ((p : EuclideanSpace ℝ (Fin 3)) 2)
    nlinarith [le_max_left m 0]

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- The operators of skeins of a collar carry the vector of the empty link onto every vector. -/
theorem exists_apply_vector_empty_eq
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L)))
    (v : bhmvStateSpace R A genera) :
    ∃ x, Φ x (bhmvStateSpace.vector R A (FramedLink.emptyLink (𝓡 3) _)) = v := by
  let a : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let e := bhmvStateSpace.vector R A
    (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion genera))
  suffices h : ⊤ ≤ LinearMap.range ((LinearMap.applyₗ e).comp Φ.toLinearMap) by
    exact h (Submodule.mem_top (x := v))
  intro w hw
  clear hw
  induction w using Submodule.Quotient.induction_on with | H z => ?_
  induction z using SkeinModule.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [Submodule.Quotient.mk_add]; exact add_mem hx hy
  | hmk t K =>
    rw [Submodule.Quotient.mk_smul]
    refine Submodule.smul_mem _ t ?_
    obtain ⟨K', hiso, hdis⟩ := exists_isIsotopic_disjoint_top (hc.isCompact_compl a) K
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
    rw [disjoint_compl_right_iff_subset] at hdis
    obtain ⟨L, hL⟩ := FramedLink.exists_map_eq hc.contMDiff hc.injective hc.bijective_mfderiv K'
      (hdis.trans (image_subset_range _ _))
    refine ⟨SkeinAlgebra.mk o R A L, ?_⟩
    have hLa : L.image ⊆ univ ×ˢ Ioi a := fun p hp => by
      obtain ⟨q, hq, hqp⟩ := hdis (show c p ∈ K'.image by
        rw [← hL, FramedLink.image_map]; exact mem_image_of_mem c hp)
      exact hc.injective hqp ▸ hq
    have he : (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion genera)).image = ∅ := by
      simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
    show Φ (SkeinAlgebra.mk o R A L) e = _
    rw [hΦ L a _ hLa (by simp [he]) (by simp [he])]
    refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
    refine Relation.EqvGen.trans _ _ _
      (.rel _ _ (FramedLink.union_comm_isotopyStep _ _ _)) ?_
    refine Relation.EqvGen.trans _ _ _ (FramedLink.empty_union _ _ rfl _) ?_
    rw [← hL]
    exact .refl _

end Collar

end Canon
