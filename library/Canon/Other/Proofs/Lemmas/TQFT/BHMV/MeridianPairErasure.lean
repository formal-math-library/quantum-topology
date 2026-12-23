import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMeridianValue
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.TrivialCircle

/-!
# Erasing meridian pairs

A core and a small meridian threaded by the Kirby colour of level `p` are `η⁻²` times nothing in
the solid torus. Through a tube the pair is erased beside any coloured link off the tube, and so
are finitely many pairs in disjoint tubes.

## Main results

* `Canon.SkeinModule.exists_linearMap_threadEach_tube_union`
* `Canon.SkeinModule.threadEach_pair_union`
* `Canon.SkeinModule.threadEach_colour_meridian_union`
* `Canon.SkeinModule.threadEach_pairs`
* `Canon.SkeinModule.threadEach_kirby_pairs`
-/

noncomputable section

open Set Function Metric Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace SolidTorus

/-- The contractions of the plane from the identity at `s = 0` to that of the tube at `s = 1`. -/
def squeezeFactor (s : ℝ) (z : ℂ) : ℂ := (√(s ^ 2 * (‖z‖ ^ 2 + 1) + 1))⁻¹ • z

/-- The contractions of the solid torus along its discs. -/
def squeeze (s : ℝ) (x : Circle × ℂ) : Circle × ℂ := (x.1, squeezeFactor s x.2)

/-- The squeeze starts at the identity. -/
lemma squeeze_zero : squeeze 0 = id := by
  funext x
  simp [squeeze, squeezeFactor]

/-- The squeeze ends at the tube. -/
lemma squeeze_one : squeeze 1 = tube := by
  funext x
  simp only [squeeze, squeezeFactor, tube, one_pow, one_mul]
  norm_num [add_assoc]

/-- The contractions form a smooth family. -/
lemma contDiff_squeezeFactor : ContDiff ℝ ∞ fun p : ℝ × ℂ => squeezeFactor p.1 p.2 :=
  (((((contDiff_fst.pow 2).mul ((contDiff_snd.norm_sq ℝ).add contDiff_const)).add
    contDiff_const).sqrt fun p => (by positivity)).inv fun p => (by positivity)).smul contDiff_snd

/-- Each contraction of the plane is injective. -/
lemma squeezeFactor_injective (s : ℝ) : Injective (squeezeFactor s) := by
  intro z w h
  have hn := congrArg norm h
  simp only [squeezeFactor, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have e : ‖z‖ = ‖w‖ := by
    have h2 := congrArg (fun t => t ^ 2) hn
    simp only [mul_pow, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s ^ 2 * (‖z‖ ^ 2 + 1) + 1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s ^ 2 * (‖w‖ ^ 2 + 1) + 1)] at h2
    field_simp at h2
    have h3 : (‖z‖ ^ 2 - ‖w‖ ^ 2) * (s ^ 2 + 1) = 0 := by linear_combination h2
    exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg w)).1
      (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by positivity)))
  simp only [squeezeFactor, e] at h
  exact smul_right_injective ℂ (inv_ne_zero (by positivity)) h

/-- Each contraction of the plane has positive Jacobian. -/
lemma det_fderiv_squeezeFactor_pos (s : ℝ) (z : ℂ) :
    0 < LinearMap.det (fderiv ℝ (squeezeFactor s) z).toLinearMap := by
  set d := s ^ 2 * (‖z‖ ^ 2 + 1) + 1 with hd'
  have hd0 : 0 < d := by positivity
  have h1 : HasFDerivAt (fun w : ℂ => s ^ 2 * (‖w‖ ^ 2 + 1) + 1)
      (s ^ 2 • (2 • innerSL ℝ z)) z :=
    ((((hasFDerivAt_id z).norm_sq.congr_fderiv (by simp)).add_const 1).const_mul
        (s ^ 2)).add_const 1
  have hd : HasFDerivAt (squeezeFactor s)
      ((√d)⁻¹ • ContinuousLinearMap.id ℝ ℂ +
        ((-((√d) ^ 2)⁻¹) • (1 / (2 * √d)) • (s ^ 2 • (2 • innerSL ℝ z))).smulRight z) z :=
    ((hasDerivAt_inv (Real.sqrt_pos.2 hd0).ne').comp_hasFDerivAt z (h1.sqrt hd0.ne')).smul
      (hasFDerivAt_id z)
  have hr : √d ^ 2 = d := Real.sq_sqrt hd0.le
  have hq : 0 < √d := Real.sqrt_pos.2 hd0
  rw [hd.fderiv, show (-((√d) ^ 2)⁻¹) • (1 / (2 * √d)) • (s ^ 2 • (2 • innerSL ℝ z)) =
    (-((√d) ^ 2)⁻¹ * (1 / (2 * √d)) * s ^ 2 * 2) • innerSL ℝ z by module,
    det_smul_id_add_smulRight]
  field_simp
  nlinarith [sq_nonneg s]

/-- The contractions of the solid torus form a smooth family. -/
lemma contMDiff_squeeze : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
    fun p : ℝ × (Circle × ℂ) => squeeze p.1 p.2 :=
  (contMDiff_fst.comp contMDiff_snd).prodMk (contDiff_squeezeFactor.comp_contMDiff
    (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))

/-- Each contraction of the solid torus is injective. -/
lemma squeeze_injective (s : ℝ) : Injective (squeeze s) := fun x y h =>
  Prod.ext (show (squeeze s x).1 = (squeeze s y).1 by rw [h])
    (squeezeFactor_injective s (show (squeeze s x).2 = (squeeze s y).2 by rw [h]))

/-- Each contraction of the solid torus is an immersion. -/
lemma injective_mfderiv_squeeze (s : ℝ) (x : Circle × ℂ) :
    Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (squeeze s) x) := by
  have hf : DifferentiableAt ℝ (squeezeFactor s) x.2 :=
    (contDiff_squeezeFactor.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have h := (hasMFDerivAt_id (I := 𝓡 1) x.1).prodMap hf.hasFDerivAt.hasMFDerivAt
  rw [show squeeze s = Prod.map id (squeezeFactor s) from rfl, h.mfderiv]
  have hinj : Injective (fderiv ℝ (squeezeFactor s) x.2) := by
    refine (LinearMap.equivOfDetNeZero _ ?_).injective
    exact (det_fderiv_squeezeFactor_pos s x.2).ne'
  rw [mfderiv_id, mfderiv_eq_fderiv]
  exact injective_id.prodMap hinj

end SolidTorus

namespace SkeinModule

open SolidTorus (coreMeridian)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ} {P Q : R[X]} {c : R} {ρ : ℝ}

/-- Beside a coloured link off a tube, threading a coloured link inside the tube is a linear
function of the skein threaded in the solid torus. -/
theorem exists_linearMap_threadEach_tube_union {τ : Circle × ℂ → M}
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
    (ho : IsOrientationPreserving SolidTorus.orientation o τ)
    (K : FramedLink I M) (hK : Disjoint K.image (range τ)) (S : Fin K.numComponents → R[X]) :
    ∃ Ψ : SkeinModule SolidTorus.orientation R A →ₗ[R] SkeinModule o R A,
      Ψ (mk SolidTorus.orientation R A (FramedLink.emptyLink _ _)) = threadEach o A K S ∧
      ∀ (C : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (P : Fin C.numComponents → R[X])
        (hd : Disjoint (C.map hτ hi ho.injective_mfderiv).image K.image),
        threadEach o A ((C.map hτ hi ho.injective_mfderiv).union K hd) (Fin.append P S) =
          Ψ (threadEach SolidTorus.orientation A C P) := by
  -- the squeezed tube has a compact neighbourhood missing `K`
  let B : Set M := τ '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hB : IsClosed B :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
  let V : TopologicalSpace.Opens M := ⟨Bᶜ, hB.isOpen_compl⟩
  obtain ⟨K₀, hK₀⟩ := K.exists_map_subtypeVal_eq V fun p hp hp' =>
    hK.notMem_of_mem_left hp (image_subset_range _ _ hp')
  have hVo := o.isOrientationPreserving_restrict V
  have hfo : IsOrientationPreserving SolidTorus.orientation o (τ ∘ SolidTorus.tube) :=
    ho.comp SolidTorus.isOrientationPreserving_tube (hτ.mdifferentiable (by simp))
      (SolidTorus.contMDiff_tube.mdifferentiable (by simp))
  have hfV : Disjoint (range (τ ∘ SolidTorus.tube)) (range (Subtype.val : V → M)) := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨v, hv⟩
    exact v.2 (hv ▸ ⟨_, ⟨mem_univ _,
      mem_closedBall_zero_iff.2 (SolidTorus.norm_tube_snd_lt_one x).le⟩, rfl⟩)
  obtain rfl := (hK₀ Subtype.val_injective hVo.injective_mfderiv).symm
  have hΨ₀ : (union₂ R A (hτ.comp SolidTorus.contMDiff_tube) (hi.comp SolidTorus.tube_injective)
      hfo contMDiff_subtype_val Subtype.val_injective hVo hfV).flip
        (threadEach (o.restrict V) A K₀ S)
          (mk SolidTorus.orientation R A (FramedLink.emptyLink _ _)) =
      threadEach o A
        (K₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv) S := by
    rw [LinearMap.flip_apply, union₂_mk_empty]
    exact (threadEach_map K₀ S contMDiff_subtype_val Subtype.val_injective hVo).symm
  refine ⟨(union₂ R A (hτ.comp SolidTorus.contMDiff_tube) (hi.comp SolidTorus.tube_injective) hfo
    contMDiff_subtype_val Subtype.val_injective hVo hfV).flip
      (threadEach (o.restrict V) A K₀ S), hΨ₀, fun C P hd => ?_⟩
  let g : ℝ → Circle × ℂ → M := fun s => τ ∘ SolidTorus.squeeze s
  have hgi : ∀ s, Injective (g s) := fun s => hi.comp (SolidTorus.squeeze_injective s)
  have hgs : ∀ s, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (SolidTorus.squeeze s) := fun s =>
    SolidTorus.contMDiff_squeeze.comp (contMDiff_const.prodMk contMDiff_id)
  have hgd : ∀ s x, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (g s) x) := fun s x => by
    rw [mfderiv_comp x (hτ.mdifferentiableAt (by simp)) ((hgs s).mdifferentiableAt (by simp))]
    exact (ho.injective_mfderiv _).comp (SolidTorus.injective_mfderiv_squeeze s x)
  have hfam := FramedLink.isSmoothFamily_map C (hτ.comp SolidTorus.contMDiff_squeeze) hgi hgd
  have hdisj : ∀ s, Disjoint (hfam.member s).image
      ((FramedLink.isSmoothFamily_const
        (K₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv)).member
          s).image := fun s => by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, hu⟩ := FramedLink.mem_image.1 hx'
    exact hK.notMem_of_mem_left (FramedLink.mem_image.2 ⟨j, u, hu⟩) (mem_range_self _)
  have hd' := FramedLink.disjoint_image_map C (hτ.comp SolidTorus.contMDiff_tube)
    (hi.comp SolidTorus.tube_injective) hfo.injective_mfderiv
    (K := K₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv)
    (by rw [FramedLink.image_map]; exact hfV.symm.mono_left (image_subset_range _ _))
  let Φl : Fin C.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (g p.1) (C.band i p.2)
  let Φr : Fin K₀.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    tangentMap I I (Subtype.val : V → M) (K₀.band i p.2)
  let Br : Fin K₀.numComponents → ℝ → TangentBundle I M := fun i t =>
    tangentMap I I (Subtype.val : V → M) (K₀.band i t)
  have hg0 : g 0 = τ := by simp [g, SolidTorus.squeeze_zero]
  have hg1 : g 1 = τ ∘ SolidTorus.tube := by simp [g, SolidTorus.squeeze_one]
  calc _ = threadEach o A ((hfam.append (FramedLink.isSmoothFamily_const _) hdisj).member 0)
        (Fin.append P S) := by
        refine (threadEach_of_band_eq (K := (C.map hτ hi ho.injective_mfderiv).union _ hd)
          (K' := (hfam.append (FramedLink.isSmoothFamily_const _) hdisj).member 0) (Equiv.refl _)
          (fun _ => false) (fun i t => ?_) _).symm
        induction i using Fin.addCases with
        | left i =>
          exact (congrFun (Fin.append_left Φl Φr i) (0, t)).trans
            ((congrArg (fun φ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I φ (C.band i t)) hg0).trans
              (congrFun (Fin.append_left (fun (i : Fin C.numComponents) t =>
                tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (C.band i t)) Br i) t).symm)
        | right i =>
          exact (congrFun (Fin.append_right Φl Φr i) (0, t)).trans
            (congrFun (Fin.append_right (fun (i : Fin C.numComponents) t =>
              tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (C.band i t)) Br i) t).symm
    _ = threadEach o A ((hfam.append (FramedLink.isSmoothFamily_const _) hdisj).member 1)
        (Fin.append P S) :=
        (hfam.append (FramedLink.isSmoothFamily_const _) hdisj).threadEach_eq _ 0 1
    _ = threadEach o A ((C.map (hτ.comp SolidTorus.contMDiff_tube)
          (hi.comp SolidTorus.tube_injective) hfo.injective_mfderiv).union _ hd')
        (Fin.append P S) := by
        refine threadEach_of_band_eq (K := (C.map (hτ.comp SolidTorus.contMDiff_tube)
          (hi.comp SolidTorus.tube_injective) hfo.injective_mfderiv).union _ hd')
          (K' := (hfam.append (FramedLink.isSmoothFamily_const _) hdisj).member 1) (Equiv.refl _)
          (fun _ => false) (fun i t => ?_) _
        induction i using Fin.addCases with
        | left i =>
          exact (congrFun (Fin.append_left Φl Φr i) (1, t)).trans
            ((congrArg (fun φ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I φ (C.band i t)) hg1).trans
              (congrFun (Fin.append_left (fun (i : Fin C.numComponents) t =>
                tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ ∘ SolidTorus.tube) (C.band i t))
                Br i) t).symm)
        | right i =>
          exact (congrFun (Fin.append_right Φl Φr i) (1, t)).trans
            (congrFun (Fin.append_right (fun (i : Fin C.numComponents) t =>
              tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ ∘ SolidTorus.tube) (C.band i t))
              Br i) t).symm
    _ = _ := threadEach_union_map C K₀ P S (hτ.comp SolidTorus.contMDiff_tube)
          (hi.comp SolidTorus.tube_injective) hfo contMDiff_subtype_val Subtype.val_injective hVo
          hfV hd'

/-- If a core and meridian threaded by `P` and `Q` are `c` times the empty link of the solid
torus, then in a tube they are `c` times nothing beside any coloured link off the tube. -/
theorem threadEach_pair_union {τ : Circle × ℂ → M} {hρ : 0 < ρ}
    (hc : threadEach SolidTorus.orientation A (coreMeridian ρ hρ) ![P, Q] =
      c • mk SolidTorus.orientation R A (FramedLink.emptyLink _ _))
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
    (ho : IsOrientationPreserving SolidTorus.orientation o τ)
    (K : FramedLink I M) (hK : Disjoint K.image (range τ)) (S : Fin K.numComponents → R[X])
    (hd : Disjoint ((coreMeridian ρ hρ).map hτ hi ho.injective_mfderiv).image K.image) :
    threadEach o A (((coreMeridian ρ hρ).map hτ hi ho.injective_mfderiv).union K hd)
        (Fin.append ![P, Q] S) = c • threadEach o A K S := by
  obtain ⟨Ψ, hΨ, h⟩ := exists_linearMap_threadEach_tube_union (A := A) hτ hi ho K hK S
  exact (h (coreMeridian ρ hρ) ![P, Q] hd).trans (by rw [hc, map_smul, hΨ])

/-- In a tube, a meridian threaded by `Q` about the core of the colour `n` multiplies the coloured
core by the value of `Q` at the eigenvalue, beside any coloured link off the tube. -/
theorem threadEach_colour_meridian_union {τ : Circle × ℂ → M}
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
    (ho : IsOrientationPreserving SolidTorus.orientation o τ) (hρ : 0 < ρ) (n : ℕ)
    (K : FramedLink I M) (hK : Disjoint K.image (range τ)) (S : Fin K.numComponents → R[X])
    (hd : Disjoint ((coreMeridian ρ hρ).map hτ hi ho.injective_mfderiv).image K.image)
    (hd' : Disjoint ((SolidTorus.coreLink 0).map hτ hi ho.injective_mfderiv).image K.image) :
    threadEach o A (((coreMeridian ρ hρ).map hτ hi ho.injective_mfderiv).union K hd)
        (Fin.append ![Chebyshev.S R (n : ℤ), Q] S) =
      Q.eval (SolidTorus.meridianValue A n) •
        threadEach o A (((SolidTorus.coreLink 0).map hτ hi ho.injective_mfderiv).union K hd')
          (Fin.append (fun _ => Chebyshev.S R (n : ℤ)) S) := by
  obtain ⟨Ψ, -, h⟩ := exists_linearMap_threadEach_tube_union (A := A) hτ hi ho K hK S
  refine ((h (coreMeridian ρ hρ) ![Chebyshev.S R (n : ℤ), Q] hd).trans ?_).trans
    (congrArg _ (h (SolidTorus.coreLink 0) (fun _ => Chebyshev.S R (n : ℤ)) hd')).symm
  rw [SolidTorus.threadEach_coreMeridian_colour, map_smul]

/-- Pairs in finitely many disjoint tubes are erased together, each for the factor `c`. -/
theorem threadEach_pairs {hρ : 0 < ρ}
    (hc : threadEach SolidTorus.orientation A (coreMeridian ρ hρ) ![P, Q] =
      c • mk SolidTorus.orientation R A (FramedLink.emptyLink _ _)) :
    ∀ {n : ℕ} (τ : Fin n → Circle × ℂ → M),
      (∀ j, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ j)) → (∀ j, Injective (τ j)) →
      (∀ j, IsOrientationPreserving SolidTorus.orientation o (τ j)) →
      Pairwise (fun i j => Disjoint (range (τ i)) (range (τ j))) →
      ∀ (K : FramedLink I M), (∀ j, Disjoint K.image (range (τ j))) →
      ∀ (S : Fin K.numComponents → R[X]) (T : FramedLink I M)
        (e : (Fin n × Fin 2) ⊕ Fin K.numComponents ≃ Fin T.numComponents),
        (∀ j (i : Fin 2) t, T.band (e (.inl (j, i))) t =
          tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ j) ((coreMeridian ρ hρ).band i t)) →
        (∀ k t, T.band (e (.inr k)) t = K.band k t) →
        threadEach o A T (Sum.elim (fun x => ![P, Q] x.2) S ∘ e.symm) =
          c ^ n • threadEach o A K S := by
  intro n
  induction n with
  | zero =>
    intro τ _ _ _ _ K _ S T e _ hk
    rw [pow_zero, one_smul, ← threadEach_of_band_eq (o := o) (A := A)
      ((Equiv.emptySum (Fin 0 × Fin 2) _).symm.trans e) (fun _ => false) hk S]
    refine congrArg (threadEach o A T) (funext fun i => ?_)
    obtain ⟨⟨⟨j, _⟩⟩ | k, rfl⟩ := e.surjective i
    · exact j.elim0
    · simp
  | succ n ih =>
    intro τ hτ hi ho hτd K hK S T e hp hk
    set C := coreMeridian ρ hρ
    have hd : Disjoint (C.map (hτ (Fin.last n)) (hi _) (ho (Fin.last n)).injective_mfderiv).image
        K.image := by
      rw [FramedLink.image_map]
      exact (hK _).symm.mono_left (image_subset_range _ _)
    let K' := (C.map (hτ (Fin.last n)) (hi _) (ho (Fin.last n)).injective_mfderiv).union K hd
    have hK' : ∀ j : Fin n, Disjoint K'.image (range (τ j.castSucc)) := fun j => by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
      induction i using Fin.addCases with
      | left i =>
        simp only [K', FramedLink.union, Fin.append_left] at hx'
        exact (hτd (Fin.castSucc_lt_last j).ne').notMem_of_mem_left (mem_range_self _) hx'
      | right i =>
        simp only [K', FramedLink.union, Fin.append_right] at hx'
        exact (hK _).notMem_of_mem_left (FramedLink.mem_image.2 ⟨i, t, rfl⟩) hx'
    let f : (Fin n × Fin 2) ⊕ Fin (2 + K.numComponents) ≃ (Fin (n + 1) × Fin 2) ⊕
        Fin K.numComponents :=
      ((Equiv.refl _).sumCongr finSumFinEquiv.symm).trans ((Equiv.sumAssoc _ _ _).symm.trans
        ((((Equiv.refl _).sumCongr (Equiv.uniqueProd (Fin 2) (Fin 1)).symm).trans
          ((Equiv.sumProdDistrib _ _ _).symm.trans
            (finSumFinEquiv.prodCongr (Equiv.refl _)))).sumCongr (Equiv.refl _)))
    have hfl : ∀ j i, f (.inl (j, i)) = .inl (j.castSucc, i) := fun j i => rfl
    have hfm : ∀ i, f (.inr (Fin.castAdd _ i)) = .inl (Fin.last n, i) := fun i => by
      simp [f, Equiv.uniqueProd]
      rfl
    have hfk : ∀ k, f (.inr (Fin.natAdd 2 k)) = .inr k := fun k => by simp [f]
    have h := ih (fun j => τ j.castSucc) (fun _ => hτ _) (fun _ => hi _) (fun _ => ho _)
      (fun a b hab => hτd (Fin.castSucc_injective n |>.ne hab)) K' hK' (Fin.append ![P, Q] S) T
      (f.trans e) (fun j i t => by
          show T.band (e (f (.inl (j, i)))) t = _; rw [hfl, hp]) fun i t => by
        induction i using Fin.addCases with
        | left i =>
          exact (congrArg (fun x => T.band (e x) t) (hfm i)).trans
            ((hp _ i t).trans (congrFun (Fin.append_left (fun (i : Fin 2) t =>
              tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ (Fin.last n)) (C.band i t)) K.band i) t).symm)
        | right i =>
          exact (congrArg (fun x => T.band (e x) t) (hfk i)).trans
            ((hk i t).trans (congrFun (Fin.append_right (fun (i : Fin 2) t =>
              tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ (Fin.last n)) (C.band i t)) K.band i) t).symm)
    rw [threadEach_pair_union hc (hτ _) (hi _) (ho _) K (hK _) S hd, smul_smul, ← pow_succ] at h
    rw [← h]
    refine congrArg (threadEach o A T) (funext fun i => ?_)
    obtain ⟨x, rfl⟩ := (f.trans e).surjective i
    show Sum.elim _ S (e.symm (e (f x))) = Sum.elim _ _ ((f.trans e).symm ((f.trans e) x))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with ⟨j, i⟩ | x
    · rw [hfl]
      rfl
    · induction x using Fin.addCases with
      | left i =>
        exact (congrArg (Sum.elim _ S) (hfm i)).trans (Fin.append_left ![P, Q] S i).symm
      | right i =>
        exact (congrArg (Sum.elim _ S) (hfk i)).trans (Fin.append_right ![P, Q] S i).symm

variable {p : ℕ} {a : ℂˣ}

/-- Meridian pairs threaded by the Kirby colour of level `p` in disjoint tubes are erased beside
any coloured link off the tubes, each for the factor `η⁻²`. -/
theorem threadEach_kirby_pairs (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hρ : 0 < ρ)
    {n : ℕ} (τ : Fin n → Circle × ℂ → M)
    (hτ : ∀ j, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ j)) (hi : ∀ j, Injective (τ j))
    (ho : ∀ j, IsOrientationPreserving SolidTorus.orientation o (τ j))
    (hτd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j)))
    (K : FramedLink I M) (hK : ∀ j, Disjoint K.image (range (τ j)))
    (S : Fin K.numComponents → ℂ[X]) (T : FramedLink I M)
    (e : (Fin n × Fin 2) ⊕ Fin K.numComponents ≃ Fin T.numComponents)
    (hpair : ∀ j (i : Fin 2) t, T.band (e (.inl (j, i))) t =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ j) ((coreMeridian ρ hρ).band i t))
    (hrest : ∀ k t, T.band (e (.inr k)) t = K.band k t) :
    threadEach o a T (Sum.elim (fun _ => Skein.levelKirbyColour a p) S ∘ e.symm) =
      ((LinkDiagram.so3Eta p a ^ 2)⁻¹) ^ n • threadEach o a K S := by
  have hω : ![Skein.levelKirbyColour a p, Skein.levelKirbyColour a p] =
      fun _ : Fin 2 => Skein.levelKirbyColour a p := by
    funext i
    fin_cases i <;> rfl
  refine Eq.trans ?_ (threadEach_pairs (R := ℂ) (A := a)
    (P := Skein.levelKirbyColour a p) (Q := Skein.levelKirbyColour a p) ?_ τ hτ hi ho hτd K hK S T e
    hpair hrest)
  · rw [hω]
  · have h := threadEach_coreMeridian_kirby hp ha hρ
    simp only [← Skein.levelKirbyColour_eq_sum] at h
    exact h

end SkeinModule

end Canon

end
