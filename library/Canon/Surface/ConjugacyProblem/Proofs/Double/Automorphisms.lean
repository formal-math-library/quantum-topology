/-
The conjugacy criterion of the double in automorphisms of the surface group.
-/
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FreeHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Surface.ConjugacyProblem.Proofs.Double.Criterion
import Canon.Surface.ConjugacyProblem.Proofs.Setting
import Canon.Surface.DehnNielsenBaer.Proofs

/-!
# The double in automorphisms

For a marked double, the boundary circles are the curves of an invariant multicurve of the
automorphism of a doubled homeomorphism, and two homeomorphisms have conjugate classes exactly
when some automorphism conjugates their automorphisms up to inner ones and permutes the circles'
classes up to inversion.

* `NormalSurfaces.Conjugacy.isInvariantMulticurve_double`
* `NormalSurfaces.Conjugacy.isConj_mk_iff_exists_mulAut`
-/

open Set Function Topology TopManifold Homeomorph Canon
open scoped Manifold ContDiff Real
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- A curve run in either direction is a curve. -/
theorem exists_signed_curve {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (x : SimpleClosedCurve (𝓡 2) X) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ y : SimpleClosedCurve (𝓡 2) X, y.toFun = fun t => x (ε * t) := by
  rcases hε with rfl | rfl
  · exact ⟨x, by simp⟩
  refine ⟨{ toFun := x.toFun ∘ fun t => -1 * t
            contMDiff_toFun := x.contMDiff_toFun.comp (ContDiff.contMDiff (by fun_prop))
            periodic := fun t => ?_
            injective_mod := fun s t h => ?_
            immersion := fun t h0 => ?_ }, rfl⟩
  · simpa [sub_eq_add_neg, add_comm] using x.periodic.sub_eq (-t)
  · obtain ⟨n, hn⟩ := x.injective_mod _ _ h
    exact ⟨-n, by push_cast; linarith⟩
  · have hd : HasFDerivAt (fun s : ℝ => -1 * s) ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) t :=
      (hasFDerivAt_id t).const_mul (-1)
    rw [((x.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hd.hasMFDerivAt).mfderiv] at h0
    refine x.immersion (-1 * t) (neg_eq_zero.1 ?_)
    refine ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) x.toFun (-1 * t)).map_neg (1 : ℝ)).symm.trans ?_
    refine Eq.trans (congrArg _ ?_) h0
    show (-1 : ℝ) = -1 * (1 : ℝ)
    ring

variable {D : Type*} [TopologicalSpace D] {x₀ : D}

/-- A free homotopy up to direction is a conjugacy up to inversion. -/
theorem sign_loopHomotopic_iff {α β : ℝ → D} {a b : FundamentalGroup D x₀}
    (hα : Periodic α 1) (hβ : Periodic β 1) (ha : LoopRepresents α a) (hb : LoopRepresents β b) :
    (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic α fun t => β (ε * t)) ↔
      IsConj a b ∨ IsConj a b⁻¹ := by
  constructor
  · rintro ⟨ε, hε, H, hH, h0, h1, hper⟩
    have hk := LoopRepresents.of_homotopy (H := ⟨H, hH⟩) (fun s t => hper s t)
      (show LoopRepresents (fun t => H (0, t)) a by simpa only [h0] using ha)
    simp only [ContinuousMap.coe_mk, h1] at hk
    rcases hε with rfl | rfl
    · exact .inl ((show LoopRepresents β a by simpa using hk).isConj hb)
    · exact .inr ((show LoopRepresents (fun t => β (-t)) a by simpa using hk).isConj
        (hb.reverse hβ))
  · intro hc
    obtain ⟨ε, hε, hrep⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        LoopRepresents (fun t => β (ε * t)) a := by
      rcases hc with h | h
      · exact ⟨1, .inl rfl, by simpa using hb.of_isConj h.symm⟩
      · exact ⟨-1, .inr rfl, by simpa using (hb.reverse hβ).of_isConj h.symm⟩
    have hper : Periodic (fun t => β (ε * t)) 1 := fun t => by
      rcases hε with rfl | rfl
      · simpa using hβ t
      · simpa [mul_add, sub_eq_add_neg] using hβ.sub_eq (-t)
    obtain ⟨H, hH, hH0, hH1⟩ := ha.exists_homotopy hrep hα hper
    exact ⟨ε, hε, H, H.continuous, hH0 0 le_rfl, hH1 1 le_rfl, hH⟩

variable {G : ℕ} (μ : SurfaceGroup G ≃* FundamentalGroup.Concat D x₀)

/-- The marking keeps and reflects conjugacy. -/
theorem isConj_marking_unop_iff {a b : SurfaceGroup G} :
    IsConj (μ a).unop (μ b).unop ↔ IsConj a b := by
  constructor <;> intro h <;> obtain ⟨z, hz⟩ := isConj_iff.1 h
  · refine isConj_iff.2 ⟨(μ.symm (MulOpposite.op z))⁻¹, μ.injective ?_⟩
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    refine MulOpposite.unop_injective ?_
    simpa [mul_assoc] using hz
  · exact isConj_iff.2 ⟨((μ z).unop)⁻¹, by simp [← hz, mul_assoc]⟩

/-- The image of a loop carries the image of its element. -/
theorem loopRepresents_image {H : D ≃ₜ D} (γ : Path (H x₀) x₀) {α : ℝ → D} {a : SurfaceGroup G}
    (h : LoopRepresents α (μ a).unop) :
    LoopRepresents (fun t => H (α t))
      (μ (((μ.trans (H.mulAutFundamentalGroup γ)).trans μ.symm) a)).unop := by
  have h' := (h.mapOfEq (H : C(D, D)) rfl).mulEquivOfPath γ
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (μ a).unop)
  have ha : μ a = FundamentalGroup.Concat.mk p := by rw [FundamentalGroup.Concat.mk, hp]; rfl
  rw [ha, Homeomorph.mulAutFundamentalGroup_concatMk]
  rw [ha] at h'
  refine (h' : LoopRepresents (fun t => H (α t)) _).of_isConj (isConj_iff.2 ⟨1, ?_⟩)
  rw [one_mul, inv_one, mul_one, FundamentalGroup.mapOfEq_apply]
  rfl

/-- Automorphisms of the group differ by an inner one when their classes in the fundamental group
agree. -/
theorem sameOuter_iff {A B : MulAut (FundamentalGroup.Concat D x₀)} :
    SameOuter ((μ.trans A).trans μ.symm) ((μ.trans B).trans μ.symm) ↔
      (QuotientGroup.mk A : OuterMulAut (FundamentalGroup.Concat D x₀)) = QuotientGroup.mk B := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨z, hz⟩
    refine MonoidHom.mem_range.2 ⟨A.symm (μ z), MulEquiv.ext fun y => A.injective ?_⟩
    have h := congrArg μ (DFunLike.congr_fun hz (μ.symm y))
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulAut.mul_apply,
      MulAut.conj_apply, map_mul, map_inv] at h
    simp [h]
  · intro h
    obtain ⟨w, hw⟩ := MonoidHom.mem_range.1 h
    refine ⟨μ.symm (A w), MulEquiv.ext fun y => μ.injective ?_⟩
    have hB : B = A * MulAut.conj w := by rw [hw, mul_inv_cancel_left]
    simp [hB]

/-- Conjugating and transporting along the marking commute. -/
theorem marking_conj (A B : MulAut (FundamentalGroup.Concat D x₀)) :
    (μ.trans A).trans μ.symm * (μ.trans B).trans μ.symm * ((μ.trans A).trans μ.symm)⁻¹ =
      (μ.trans (A * B * A⁻¹)).trans μ.symm :=
  MulEquiv.ext fun y => by simp [MulAut.inv_def]

variable {F : Type*} [TopologicalSpace F] [CompactSpace F] [ConnectedSpace F] {j₁ j₂ : F → D}
  {k : ℕ}

/-- The boundary circles give an invariant multicurve of a doubled homeomorphism. -/
theorem isInvariantMulticurve_double (hF : IsTopologicalManifold 2 F)
    (hj : IsGluedDouble 2 j₁ j₂) (hD : Surface.IsOfType D G 0 0) (hG : 2 ≤ G)
    (c : Fin k → C(Circle, F)) (hinj : ∀ i, Injective (c i))
    (hdisj : Pairwise fun i i' => Disjoint (range (c i)) (range (c i')))
    (hcov : ⋃ i, range (c i) = boundary 2 F) (hk : 0 < k) {C : Fin k → SurfaceGroup G}
    (hC : ∀ i, LoopRepresents (fun t => j₁ (c i (Circle.exp (2 * π * t)))) (μ (C i)).unop)
    {f : F ≃ₜ F} {Df : D ≃ₜ D}
    (hf : (∀ p, Df (j₁ p) = j₁ (f p)) ∧ ∀ p, Df (j₂ p) = j₂ (f p)) (γ : Path (Df x₀) x₀) :
    IsInvariantMulticurve ![(μ.trans (Df.mulAutFundamentalGroup γ)).trans μ.symm] C := by
  obtain ⟨e, P, Φ, x, a, h, hxc⟩ := exists_isCutDouble hF hj hD hG c hinj hdisj hcov hk
  have := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hper : ∀ i, Periodic (fun t : ℝ => j₁ (c i (Circle.exp (2 * π * t)))) 1 := fun i t => by
    simp [mul_add, Circle.exp_add, Circle.exp_two_pi]
  refine ⟨?_, fun r j => ?_⟩
  · choose ε hε hh using hxc
    choose y hy using fun i => exists_signed_curve (x i) (hε i)
    have hyr : ∀ i, Set.range (y i).toFun = (x i).range := fun i => by
      rw [hy]
      simpa using (x i).range_comp_mul id (hε i)
    obtain ⟨μ', hμ'⟩ : ∃ μ' : SurfaceGroup G ≃* FundamentalGroup.Concat (Surface.standard G) (e x₀),
        ∀ g, (μ' g).unop =
          FundamentalGroup.mapOfEq (e : C(D, Surface.standard G)) rfl (μ g).unop := by
      let m := FundamentalGroup.mapOfEq (e : C(D, Surface.standard G)) (rfl : e x₀ = e x₀)
      have hm : Bijective m := by
        let m' := FundamentalGroup.mapOfEq (e.symm : C(Surface.standard G, D))
          (e.symm_apply_apply x₀)
        have hl : ∀ g, m' (m g) = g := fun g => by
          induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
          simp only [m, m', FundamentalGroup.mapOfEq_apply]
          exact congrArg Path.Homotopic.Quotient.mk
            (Path.ext (funext fun t => e.symm_apply_apply (p t)))
        have hr : ∀ g, m (m' g) = g := fun g => by
          induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
          simp only [m, m', FundamentalGroup.mapOfEq_apply]
          exact congrArg Path.Homotopic.Quotient.mk
            (Path.ext (funext fun t => e.apply_symm_apply (p t)))
        exact ⟨LeftInverse.injective hl, RightInverse.surjective hr⟩
      exact ⟨μ.trans (MulEquiv.op (MulEquiv.ofBijective m hm)), fun g => rfl⟩
    have hrep : ∀ i, LoopRepresents (y i).toFun (μ' (C i)).unop := fun i => by
      obtain ⟨H, hH, h0, h1, hp⟩ := ((hh i).comp_mul (hε i)).symm
      have hεε : ε i * ε i = 1 := by rcases hε i with e | e <;> rw [e] <;> norm_num
      have hk := LoopRepresents.of_homotopy (H := ⟨H, hH⟩) (fun s t => hp s t)
        (show LoopRepresents (fun t => H (0, t)) (μ' (C i)).unop by
          rw [hμ']
          simpa [h0, ← mul_assoc, hεε, comp_def] using
            (hC i).mapOfEq (e : C(D, Surface.standard G)) rfl)
      simpa [h1, hy] using hk
    refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, e x₀, μ', y,
      Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _), hrep,
      fun i hi => ?_, fun i i' hne => ⟨?_, ?_⟩⟩
    · -- the curve would be null-homotopic
      have h1 := hrep i
      rw [hi, map_one, MulOpposite.unop_one] at h1
      have hconst : LoopRepresents (fun _ : ℝ => e x₀)
          (1 : FundamentalGroup (Surface.standard G) (e x₀)) :=
        ⟨Path.refl _, Path.refl _, fun _ => rfl, by
          simp; rfl⟩
      obtain ⟨δ, hδ, hd⟩ := (sign_loopHomotopic_iff (y i).periodic (fun _ => rfl) h1 hconst).2
        (.inl (IsConj.refl 1))
      have := hd.comp_mul (hε i)
      have hεε : ε i * ε i = 1 := by rcases hε i with e | e <;> rw [e] <;> norm_num
      simp only [hy, ← mul_assoc, hεε, one_mul] at this
      exact h.not_null i _ this
    · rw [hyr, hyr]
      exact h.disjoint hne
    · rintro ⟨δ, hδ, hd⟩
      rw [hy, show (fun t => (y i') (δ * t)) = fun t => x i' (ε i' * (δ * t)) by
        funext t; rw [hy]] at hd
      refine h.not_isHomotopicTo hne ⟨ε i' * δ * ε i, ?_, ?_⟩
      · rcases hε i with e₁ | e₁ <;> rcases hε i' with e₂ | e₂ <;> rcases hδ with e₃ | e₃ <;>
          rw [e₁, e₂, e₃] <;> norm_num
      · have hεε : ε i * ε i = 1 := by rcases hε i with e | e <;> rw [e] <;> norm_num
        have := hd.comp_mul (hε i)
        simpa only [← mul_assoc, hεε, one_mul] using this
  · obtain rfl : r = 0 := Subsingleton.elim r 0
    obtain ⟨i', hi'⟩ := exists_loopHomotopic_circle hF hj hD hG c hinj hdisj hcov hk hf.1 j
    refine ⟨i', ?_⟩
    have hc := (sign_loopHomotopic_iff (hper j |>.comp Df) (hper i')
      (loopRepresents_image μ γ (hC j)) (hC i')).1 hi'
    rw [show ((μ (C i')).unop)⁻¹ = (μ (C i')⁻¹).unop by rw [map_inv, MulOpposite.unop_inv],
      isConj_marking_unop_iff, isConj_marking_unop_iff, isConj_comm, isConj_iff, isConj_comm,
      isConj_iff] at hc
    rcases hc with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨z, .inl hz.symm⟩
    · exact ⟨z, .inr hz.symm⟩

/-- **The criterion in automorphisms.** -/
theorem isConj_mk_iff_exists_mulAut (hF : IsTopologicalManifold 2 F)
    (hj : IsGluedDouble 2 j₁ j₂) (hD : Surface.IsOfType D G 0 0) (hG : 2 ≤ G)
    (c : Fin k → C(Circle, F)) (hinj : ∀ i, Injective (c i))
    (hdisj : Pairwise fun i i' => Disjoint (range (c i)) (range (c i')))
    (hcov : ⋃ i, range (c i) = boundary 2 F) (hk : 0 < k) {C : Fin k → SurfaceGroup G}
    (hC : ∀ i, LoopRepresents (fun t => j₁ (c i (Circle.exp (2 * π * t)))) (μ (C i)).unop)
    {f g : F ≃ₜ F} {Df Dg : D ≃ₜ D}
    (hf : (∀ p, Df (j₁ p) = j₁ (f p)) ∧ ∀ p, Df (j₂ p) = j₂ (f p))
    (hg : (∀ p, Dg (j₁ p) = j₁ (g p)) ∧ ∀ p, Dg (j₂ p) = j₂ (g p))
    (γf : Path (Df x₀) x₀) (γg : Path (Dg x₀) x₀) :
    IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g) ↔
      ∃ θ : MulAut (SurfaceGroup G),
        SameOuter (θ * (μ.trans (Df.mulAutFundamentalGroup γf)).trans μ.symm * θ⁻¹)
          ((μ.trans (Dg.mulAutFundamentalGroup γg)).trans μ.symm) ∧
        ∀ j, ∃ j' y, θ (C j) = y * C j' * y⁻¹ ∨ θ (C j) = y * (C j')⁻¹ * y⁻¹ := by
  have hconn := hD.connectedSpace
  have : LocallyPathConnectedSpace D := by
    obtain ⟨e⟩ := hD.nonempty_homeomorph_standard
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Surface.standard G)
    exact e.symm.isQuotientMap.locallyPathConnectedSpace
  have : PathConnectedSpace D := pathConnectedSpace_iff_connectedSpace.2 hconn
  obtain ⟨-, hinjO⟩ := Surface.toOuterMulAut_injective_proved (by omega : 1 ≤ G) hD x₀
  obtain ⟨-, -, hsurjO⟩ := Surface.toOuterMulAut_surjective_proved (by omega : 1 ≤ G) hD x₀
  have hout : ∀ (u : D ≃ₜ D) (γ : Path (u x₀) x₀),
      MappingClassGroup.toOuterMulAut x₀ (MappingClassGroup.mk u) =
        QuotientGroup.mk (u.mulAutFundamentalGroup γ) := fun u γ =>
    Homeomorph.toOuterMulAut_eq_mk x₀ u γ
  have hclass : ∀ (H : D ≃ₜ D) (γ : Path (H x₀) x₀),
      MappingClassGroup.mk H * MappingClassGroup.mk Df * (MappingClassGroup.mk H)⁻¹ =
        MappingClassGroup.mk Dg ↔
      SameOuter ((μ.trans (H.mulAutFundamentalGroup γ)).trans μ.symm *
          (μ.trans (Df.mulAutFundamentalGroup γf)).trans μ.symm *
          ((μ.trans (H.mulAutFundamentalGroup γ)).trans μ.symm)⁻¹)
        ((μ.trans (Dg.mulAutFundamentalGroup γg)).trans μ.symm) := fun H γ => by
    rw [marking_conj, sameOuter_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, ← hout H γ, ← hout Df γf, ← hout Dg γg, ← map_inv, ← map_mul,
      ← map_mul, hinjO.eq_iff]
  have hcurve : ∀ (H : D ≃ₜ D) (γ : Path (H x₀) x₀) (j j' : Fin k),
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        Surface.LoopHomotopic (fun t => H (j₁ (c j (Circle.exp (2 * π * t)))))
          fun t => j₁ (c j' (Circle.exp (2 * π * (ε * t))))) ↔
      ∃ y, ((μ.trans (H.mulAutFundamentalGroup γ)).trans μ.symm) (C j) = y * C j' * y⁻¹ ∨
        ((μ.trans (H.mulAutFundamentalGroup γ)).trans μ.symm) (C j) = y * (C j')⁻¹ * y⁻¹ :=
    fun H γ j j' => by
    refine (sign_loopHomotopic_iff (β := fun t => j₁ (c j' (Circle.exp (2 * π * t))))
      (fun t => by simp [mul_add, Circle.exp_add, Circle.exp_two_pi])
      (fun t => by simp [mul_add, Circle.exp_add, Circle.exp_two_pi])
      (loopRepresents_image μ γ (hC j)) (hC j')).trans ?_
    rw [show ((μ (C j')).unop)⁻¹ = (μ (C j')⁻¹).unop by rw [map_inv, MulOpposite.unop_inv],
      isConj_marking_unop_iff, isConj_marking_unop_iff, isConj_comm, isConj_iff,
      isConj_comm, isConj_iff, exists_or]
    simp only [eq_comm]
  rw [isConj_mk_iff_double hF hj hD hG c hinj hdisj hcov hk hf hg]
  constructor
  · rintro ⟨H, hH, hcurves⟩
    let γ := PathConnectedSpace.somePath (H x₀) x₀
    exact ⟨_, (hclass H γ).1 hH, fun j => (hcurves j).imp fun j' hj' => (hcurve H γ j j').1 hj'⟩
  · rintro ⟨θ, hθ, hcurves⟩
    obtain ⟨m, hm⟩ := hsurjO (QuotientGroup.mk ((μ.symm.trans θ).trans μ))
    obtain ⟨⟨H, hH⟩, rfl⟩ := QuotientGroup.mk'_surjective _ m
    let γ := PathConnectedSpace.somePath (H x₀) x₀
    have hA := (hout H γ).symm.trans hm
    obtain ⟨z, hz⟩ : SameOuter θ ((μ.trans (H.mulAutFundamentalGroup γ)).trans μ.symm) := by
      have := (sameOuter_iff μ).2 hA.symm
      rwa [show (μ.trans ((μ.symm.trans θ).trans μ)).trans μ.symm = θ from
        MulEquiv.ext fun y => by simp] at this
    refine ⟨H, (hclass H γ).2 ?_, fun j => ?_⟩
    · obtain ⟨w, hw⟩ := hθ
      rw [hz]
      refine ⟨w * θ ((μ.trans (Df.mulAutFundamentalGroup γf)).trans μ.symm (θ.symm z)) * z⁻¹,
        MulEquiv.ext fun y => ?_⟩
      simp [hw, MulAut.inv_def, mul_assoc]
    · obtain ⟨j', y, hy⟩ := hcurves j
      refine ⟨j', (hcurve H γ j j').2 ⟨z * y, ?_⟩⟩
      rw [hz, MulAut.mul_apply, MulAut.conj_apply]
      rcases hy with hy | hy
      · exact .inl (by rw [hy]; simp [mul_assoc])
      · exact .inr (by rw [hy]; simp [mul_assoc])

end NormalSurfaces.Conjugacy
