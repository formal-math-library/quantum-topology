/-
Removing a standard solid torus in a ball does not raise the upper growth rate.
-/
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TrivialCircle.BallModel
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TrivialCircle.BallUnion
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TrivialCircle.UnknotValue
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TubesRate

/-!
# A trivial circle

A trivial circle in a ball of a manifold bounded by tori multiplies the SO(3) state sum at an odd
level `r` by a sum of fewer than `r` squared quantum integers, so it does not change the
exponential rate.

## Main results

* `TuraevViro.upperGrowthRate_le_of_trivialCircle`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real ENNReal

namespace Canon.SkeinModule

variable {X : ClosedOrientedManifold 3} {k m : ℕ}

/-- The sum of squared coloured values with a trivial circle is at most `m³` times the sum
without. -/
private theorem sum_norm_sq_threadEach_trivialCircle_le {a : ℂˣ} (ha : ‖(a : ℂ)‖ = 1)
    (Φ : SkeinModule X.orientation ℂ a →ₗ[ℂ] ℂ) {f : EuclideanSpace ℝ (Fin 3) → X.carrier}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving (standardOrientation 3) X.orientation f)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (e₁ : Fin 1 ≃ Fin K.numComponents)
    (hK : ∀ i u, K.band i u = (⟨!₂[2 * Real.cos (2 * π * u), 2 * Real.sin (2 * π * u), 0],
      (2 / √3) • Skein.vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
    (C C' : FramedLink (𝓡 3) X.carrier) (eC : Fin (k + 1) ≃ Fin C.numComponents)
    (eC' : Fin k ≃ Fin C'.numComponents) (hC' : Disjoint C'.image (closure (range f)))
    (hb : ∀ j u, C'.band (eC' j) u = C.band (eC j.castSucc) u)
    (hlast : ∀ u, C.band (eC (Fin.last k)) u = tangentMap (𝓡 3) (𝓡 3) f
      (⟨!₂[2 * Real.cos (2 * π * u), 2 * Real.sin (2 * π * u), 0],
        (2 / √3) • Skein.vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    ∑ c : Fin (k + 1) → Fin m, ‖Φ (threadEach X.orientation a C
        fun i => Polynomial.Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2 ≤
      (m : ℝ) ^ 3 * ∑ c : Fin k → Fin m, ‖Φ (threadEach X.orientation a C'
        fun i => Polynomial.Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ))‖ ^ 2 := by
  set K' := K.map hf hinj ho.injective_mfderiv
  have hd : Disjoint K'.image C'.image := by
    rw [FramedLink.image_map]
    exact (hC'.mono_right ((image_subset_range _ _).trans subset_closure)).symm
  let e : Fin (K'.union C' hd).numComponents ≃ Fin C.numComponents :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans ((eC'.symm.sumCongr e₁.symm).trans
      (finSumFinEquiv.trans eC)))
  have he₀ : ∀ i, e (Fin.castAdd _ i) = eC (Fin.last k) := fun i => by
    show eC (finSumFinEquiv ((eC'.symm.sumCongr e₁.symm)
      ((finSumFinEquiv.symm (Fin.castAdd _ i)).swap))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact congrArg eC (Fin.ext (show k + (e₁.symm i : ℕ) = k by rw [Fin.val_eq_zero]; rfl))
  have he₁ : ∀ j, e (Fin.natAdd _ j) = eC (eC'.symm j).castSucc := fun j => by
    show eC (finSumFinEquiv ((eC'.symm.sumCongr e₁.symm)
      ((finSumFinEquiv.symm (Fin.natAdd _ j)).swap))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hband : ∀ i u, C.band (e i) u = (K'.union C' hd).band i u := fun i u => by
    show _ = Fin.append K'.band C'.band i u
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, he₀, hlast, ← hK i u]
      rfl
    | right j => rw [Fin.append_right, he₁, ← hb, eC'.apply_symm_apply]
  set g : (Fin k → Fin m) → ℝ := fun c => ‖Φ (threadEach X.orientation a C'
    fun i => Polynomial.Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ))‖ ^ 2
  have key : ∀ p : Fin m × (Fin k → Fin m), ‖Φ (threadEach X.orientation a C fun i =>
      Polynomial.Chebyshev.S ℂ ((Fin.snoc (α := fun _ => Fin m) p.2 p.1 (eC.symm i) : ℕ) : ℤ))‖ ^ 2
      ≤ (m : ℝ) ^ 2 * g p.2 := fun ⟨j, c⟩ => by
    set P : Fin C.numComponents → Polynomial ℂ := fun i =>
      Polynomial.Chebyshev.S ℂ ((Fin.snoc (α := fun _ => Fin m) c j (eC.symm i) : ℕ) : ℤ)
    have hP : P ∘ e = Fin.append (fun _ => Polynomial.Chebyshev.S ℂ ((j : ℕ) : ℤ))
        (fun i => Polynomial.Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ)) := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        show P (e (Fin.castAdd _ i)) = _
        simp only [P, he₀ i, Equiv.symm_apply_apply, Fin.snoc_last, Fin.append_left]
      | right i =>
        show P (e (Fin.natAdd _ i)) = _
        simp only [P, he₁ i, Equiv.symm_apply_apply, Fin.snoc_castSucc, Fin.append_right]
    have h := threadEach_of_band_eq (R := ℂ) (o := X.orientation) (A := a) e (fun _ => false)
      hband (P ∘ e)
    rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id, hP] at h
    have h' := h.trans (threadEach_union_ball hf hinj ho C' hC' K hd
      (fun _ => Polynomial.Chebyshev.S ℂ ((j : ℕ) : ℤ)) _)
    rw [spaceBracket_threadEach_roundCircle K (e₁ 0)
      (fun i => e₁.symm.injective (Subsingleton.elim _ _)) (by positivity) (hK _)] at h'
    rw [h', map_smul, norm_smul, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    exact (norm_eval_chebyshevS_neg_le ha j).trans (by exact_mod_cast j.2)
  calc ∑ c : Fin (k + 1) → Fin m, ‖Φ (threadEach X.orientation a C
          fun i => Polynomial.Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2
      = ∑ p : Fin m × (Fin k → Fin m), ‖Φ (threadEach X.orientation a C fun i =>
          Polynomial.Chebyshev.S ℂ
            ((Fin.snoc (α := fun _ => Fin m) p.2 p.1 (eC.symm i) : ℕ) : ℤ))‖ ^ 2 :=
        (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (k + 1) => Fin m) _).symm
    _ ≤ ∑ p : Fin m × (Fin k → Fin m), (m : ℝ) ^ 2 * g p.2 :=
        Finset.sum_le_sum fun p _ => key p
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

end Canon.SkeinModule

namespace TuraevViro

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- **A trivial circle.**  Removing from a manifold bounded by tori the standard solid torus in an
embedded copy of space does not raise the upper growth rate. -/
theorem upperGrowthRate_le_of_trivialCircle (B : Manifold3.BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsOpenEmbedding e)
    (hei : ∀ x, e x ∉ TopManifold.boundary 3 M) {A : ℝ}
    (hM : ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ (A : EReal)) :
    ∀ T : GluedTetrahedra ↥(e '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1})ᶜ,
      T.upperGrowthRate ≤ A := by
  intro T'
  obtain ⟨T⟩ := nonempty_gluedTetrahedra_of_boundaryTori B μ
  obtain ⟨X, t, f, h, hf, hinj, ho, hdisj, hlast, ⟨g⟩, ⟨g'⟩⟩ := B.exists_ballModel μ he hei
  have h' := h.comp_embedding Fin.castSuccEmb
  obtain ⟨σ, hσe, hσl, -, -, hσt⟩ := exists_circleTube
  let K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨1, _, (isTubeSystem_comp_tubeCover (τ := fun _ : Fin 1 => σ) (fun _ => hσl)
      (fun _ => hσe.injective) fun i j _ _ _ => Subsingleton.elim i j).isFramedLinkBand_straight
        (c := fun _ => 0) (w := fun _ => 1) fun _ => one_ne_zero⟩
  refine (T'.upperGrowthRate_le_of_sum_le T h h' g' g 3
    fun m a ha Φ C' C eC' eC hC' hC => ?_).trans (hM T)
  have hC'd : Disjoint C'.image (closure (range f)) := by
    refine disjoint_left.2 fun x hx => ?_
    obtain ⟨i, u, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, rfl⟩ := eC'.surjective i
    refine disjoint_left.1 (hdisj j) ⟨Circle.exp (2 * π * u), ?_⟩
    exact (congrArg Bundle.TotalSpace.proj (hC' j u)).symm
  refine (SkeinModule.sum_norm_sq_threadEach_trivialCircle_le ha Φ hf hinj ho K (Equiv.refl _)
    (fun _ u => hσt u) C C' eC eC' hC'd (fun j u => (hC' j u).trans (hC _ u).symm)
    fun u => (hC _ u).trans (hlast u)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (by omega : m ≤ 2 * m + 1)) 3) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end TuraevViro

end
