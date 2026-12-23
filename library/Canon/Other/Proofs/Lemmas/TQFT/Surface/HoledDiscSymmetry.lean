import Canon.Other.Proofs.Lemmas.TQFT.Surface.CirclePermutation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.HoledDiscBordism

/-!
# Rotations of discs with holes

The ends of a disc with holes, read as a bordism of circle powers, in the plane; and a rotation
about the origin which permutes the holes turns the bordism precomposed with a permutation of the
incoming circles into the bordism followed by one of the outgoing circles.

## Main results

* `HoledDisc.val_inCollar`, `HoledDisc.val_outCollar`: the collars in the plane;
* `HoledDisc.exists_rotation_relation`: the relation given by a rotation permuting the holes.
-/

open scoped Manifold Topology ContDiff
open Function Set Filter CategoryTheory

noncomputable section

namespace Canon.Manifold

open TQFT

/-- Multiplication by a nonzero complex number preserves the orientation of the plane. -/
theorem isOrientationPreserving_mul_left {c : ℂ} (hc : c ≠ 0) :
    IsOrientationPreserving planeOrientation planeOrientation fun z ↦ c * z := fun z ↦ by
  have hd : differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ c * z) z = ContinuousLinearMap.mul ℝ ℂ c := by
    rw [differential, mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.fderiv
  show PreservesOrientation (differential _ _ _ _).toLinearMap _ _
  rw [hd]
  set b := Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  refine preservesOrientation_of_isPositiveFrame ?_ (isPositiveFrame_orientation_self b) rfl ?_
  · exact (Equiv.mulLeft₀ c hc).bijective
  · refine (Basis.isPositiveFrame_orientation _).2 ?_
    rw [Module.Basis.det_reindex, Module.Basis.det_apply, Matrix.det_fin_two]
    have := Complex.normSq_pos.2 hc
    simp [b, Module.Basis.toMatrix_apply, frameMap, Complex.coe_basisOneI_repr,
      Complex.normSq_apply] at this ⊢
    linarith

namespace PlanarDomain

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T]
  [IsManifold (𝓡 1) ∞ T] (D : PlanarDomain T)

/-- A self-map of a planar domain given by a smooth map of the plane which acts on the collar
through a diffeomorphism of the boundary is smooth. -/
theorem contMDiff_of_val {Φ : D.Surface → D.Surface} {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgi : Injective g) (hΦ : ∀ z, D.val (Φ z) = g (D.val z)) (τ : T ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ T)
    (hcol : ∀ p, Φ (D.collar p) = D.collar (τ p.1, p.2)) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ Φ := fun z ↦ by
  by_cases hz : z ∈ D.collar '' {p | p.2 = 0}
  · obtain ⟨p, -, rfl⟩ := hz
    refine (D.isLocalDiffeomorph_collar p).contMDiffAt_comp_iff_o.1 ?_
    rw [show Φ ∘ D.collar = D.collar ∘ Prod.map τ id from funext hcol]
    exact (D.isLocalDiffeomorph_collar.contMDiff.comp
      (τ.contMDiff.prodMap contMDiff_id)) p
  · have hz' : Φ z ∉ D.collar '' {p | p.2 = 0} := by
      rintro ⟨⟨u, s⟩, hs, he⟩
      refine hz ⟨(τ.symm u, s), hs, D.val_injective (hgi ?_)⟩
      rw [← hΦ, ← hΦ, hcol, τ.apply_symm_apply, he]
    have h₁ := D.isLocalDiffeomorphAt_val hz'
    have hcont : Continuous Φ := by
      rw [D.isEmbedding_val.continuous_iff, show D.val ∘ Φ = g ∘ D.val from funext hΦ]
      exact hg.continuous.comp D.continuous_val
    have hgv : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (D.val ∘ Φ) z := by
      rw [show D.val ∘ Φ = g ∘ D.val from funext hΦ]
      exact hg.contMDiff.comp D.contMDiff_val z
    refine (h₁.localInverse_isLocalDiffeomorphAt.contMDiffAt.comp z hgv).congr_of_eventuallyEq ?_
    exact (hcont.continuousAt.eventually h₁.localInverse_eventuallyEq_left).mono fun w hw ↦ hw.symm

/-- A diffeomorphism of the plane preserving a planar domain and acting on its collar through a
diffeomorphism of the boundary restricts to a diffeomorphism of the domain. -/
theorem exists_diffeomorph (g : ℂ ≃ ℂ) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g.symm)
    (hmem : ∀ z, g z ∈ D.carrier ↔ z ∈ D.carrier) (τ : T ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ T)
    (hcol : ∀ p : T × ℝ, g (D.collarMap p) = D.collarMap (τ p.1, p.2)) :
    ∃ Φ : D.Surface ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯ D.Surface,
      (∀ z, D.val (Φ z) = g (D.val z)) ∧ ∀ p, Φ (D.collar p) = D.collar (τ p.1, p.2) := by
  let Φ : D.Surface ≃ D.Surface := Equiv.subtypeEquiv g fun z ↦ (hmem z).symm
  have h₁ : ∀ p, Φ (D.collar p) = D.collar (τ p.1, p.2) := fun p ↦ D.val_injective (hcol _)
  refine ⟨⟨Φ, D.contMDiff_of_val hg g.injective (fun _ ↦ rfl) τ h₁,
    D.contMDiff_of_val hg' g.symm.injective (fun _ ↦ rfl) τ.symm fun p ↦ Φ.injective ?_⟩,
    fun _ ↦ rfl, h₁⟩
  rw [Φ.apply_symm_apply, h₁, τ.apply_symm_apply]

end PlanarDomain

namespace HoledDisc

variable {n p q : ℕ} (D : HoledDisc n) (c : Fin p → Option (Fin n)) (d : Fin q → Option (Fin n))
  (h : Bijective (Sum.elim c d))

/-- The incoming collar in the plane. -/
theorem val_inCollar (i : Fin p) (u : Circle) (t : EuclideanHalfSpace 1) :
    (D.domain (boundary c d h)).val ((D.bordism c d h).inCollar (circlePowerIncl p i u, t)) =
      D.endCollar (c i) (turn (runs (c i) true) u, halfLineCoord t) := by
  show D.collarMap (boundary c d h) _ = _
  simp [collarMap, boundary, boundaryPoint, circleIndex_incl, circleAngle_incl]

/-- The outgoing collar in the plane. -/
theorem val_outCollar (i : Fin q) (u : Circle) (t : EuclideanHalfSpace 1) :
    (D.domain (boundary c d h)).val ((D.bordism c d h).outCollar (circlePowerIncl q i u, t)) =
      D.endCollar (d i) (turn (runs (d i) false) u, halfLineCoord t) := by
  show D.collarMap (boundary c d h) _ = _
  simp [collarMap, boundary, boundaryPoint, circleIndex_incl, circleAngle_incl]

/-- An end collar under a rotation which permutes the holes. -/
theorem mul_endCollar {ζ : Circle} {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i, (ζ : ℂ) * D.centre i = D.centre (π i)) (e : Option (Fin n)) (x : Circle × ℝ) :
    (ζ : ℂ) * D.endCollar e x = D.endCollar (e.map π) (ζ * x.1, x.2) := by
  cases e with
  | none => simp [endCollar, polarCollar]; ring
  | some i => simp [endCollar, polarCollar, ← hπ]; ring

end HoledDisc

end Canon.Manifold

namespace Canon.Manifold.HoledDisc

open TQFT

variable {n p q : ℕ} (D : HoledDisc n) (c : Fin p → Option (Fin n)) (d : Fin q → Option (Fin n))
  (h : Bijective (Sum.elim c d))

/-- A rotation permuting the holes, and with them the incoming and outgoing circles, makes a
permutation of the incoming circles before the bordism equal to one of the outgoing circles
after it. -/
theorem exists_rotation_relation {ζ : Circle} {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin p)}
    {σ' : Equiv.Perm (Fin q)} (hπ : ∀ i, (ζ : ℂ) * D.centre i = D.centre (π i))
    (hc : ∀ i, (c i).map π = c (σ i)) (hd : ∀ i, (d i).map π = d (σ' i)) :
    ∃ (ρ : (circlePower p).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower p).manifold.carrier)
      (hρ : _)
      (τ : (circlePower q).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower q).manifold.carrier)
      (hτ : _),
      (∀ i z, ρ (circlePowerIncl p i z) ∈ range (circlePowerIncl p (σ i))) ∧
      (∀ i z, τ (circlePowerIncl q i z) ∈ range (circlePowerIncl q (σ' i))) ∧
      Bord.ofDiffeomorph ρ hρ ≫
          Bord.homMk (X := circlePower p) (Y := circlePower q) (D.bordism c d h) =
        Bord.homMk (X := circlePower p) (Y := circlePower q) (D.bordism c d h) ≫
          Bord.ofDiffeomorph τ hτ := by
  obtain ⟨ρ, hρ, hρi⟩ := exists_circlePower_permutation σ
    fun i => bif runs (c i) true then ζ else ζ⁻¹
  obtain ⟨τ, hτ, hτi⟩ := exists_circlePower_permutation σ'
    fun i => bif runs (d i) false then ζ else ζ⁻¹
  refine ⟨ρ, hρ, τ, hτ, fun i z => ⟨_, (hρi i z).symm⟩, fun i z => ⟨_, (hτi i z).symm⟩, ?_⟩
  rw [Bord.ofDiffeomorph_comp_homMk, Bord.homMk_comp_ofDiffeomorph]
  have hruns : ∀ (e : Option (Fin n)) (b : Bool), runs (e.map π) b = runs e b := fun e b => by
    cases e <;> rfl
  have hturn : ∀ (b : Bool) (u : Circle), ζ * turn b u = turn b ((bif b then ζ else ζ⁻¹) * u) :=
    fun b u => by
      cases b
      · simp [turn_false, mul_comm]
      · rfl
  set Ω := D.domain (boundary c d h)
  have hn : ∀ z : ℂ, ‖(ζ : ℂ) * z‖ = ‖z‖ := fun z => by rw [norm_mul, Circle.norm_coe, one_mul]
  have hmem : ∀ z, (ζ : ℂ) * z ∈ D.carrier ↔ z ∈ D.carrier := fun z => by
    simp only [carrier, mem_ofPred_eq, hn]
    refine and_congr_left fun _ => π.forall_congr_right.symm.trans (forall_congr' fun i => ?_)
    rw [← hπ, ← mul_sub, hn]
  have hcol : ∀ x : ((circlePower p).manifold.carrier ⊕ (circlePower q).manifold.carrier) × ℝ,
      (ζ : ℂ) * Ω.collarMap x = Ω.collarMap ((Diffeomorph.sumCongr ρ τ) x.1, x.2) := by
    rintro ⟨x | x, t⟩ <;> obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl x
    · show (ζ : ℂ) * D.collarMap (boundary c d h) _ =
        D.collarMap (boundary c d h) (Sum.inl (ρ _), t)
      rw [hρi]
      simp [collarMap, boundary, boundaryPoint, circleIndex_incl, circleAngle_incl,
        D.mul_endCollar hπ, ← hc, hruns, hturn]
    · show (ζ : ℂ) * D.collarMap (boundary c d h) _ =
        D.collarMap (boundary c d h) (Sum.inr (τ _), t)
      rw [hτi]
      simp [collarMap, boundary, boundaryPoint, circleIndex_incl, circleAngle_incl,
        D.mul_endCollar hπ, ← hd, hruns, hturn]
  obtain ⟨Φ, hΦ, hΦc⟩ := Ω.exists_diffeomorph (Equiv.mulLeft₀ (ζ : ℂ) (by simp))
    (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id) hmem
    (Diffeomorph.sumCongr ρ τ) hcol
  have hΦo : IsOrientationPreserving Ω.orientation Ω.orientation Φ := fun z => by
    have hv : MDifferentiable (collarModel 1) 𝓘(ℝ, ℂ) Ω.val :=
      Ω.contMDiff_val.mdifferentiable (by simp)
    refine PreservesOrientationAt.of_comp_left (f := Φ) (g := Ω.val)
      (Ω.isOrientationPreserving_val _) ?_ (hv _) (Φ.mdifferentiable (by simp) z)
    rw [show Ω.val ∘ Φ = (fun w : ℂ => (ζ : ℂ) * w) ∘ Ω.val from funext hΦ]
    exact (isOrientationPreserving_mul_left (by simp)).comp Ω.isOrientationPreserving_val
      (differentiable_id.const_mul (ζ : ℂ)).mdifferentiable hv z
  refine (Bord.homMk_sound (W := (D.bordism c d h).postcomp τ hτ)
    (W' := (D.bordism c d h).precomp ρ hρ) ⟨Φ, ?_, fun x => ?_, fun y => ?_⟩).symm
  · exact isOrientationPreserving_neg_neg_iff.2 hΦo
  · exact .of_forall fun a => hΦc (Sum.inl a.1, a.2)
  · refine .of_forall fun a => (hΦc (Sum.inr (τ.symm a.1), a.2)).trans ?_
    show Ω.collar (Sum.inr (τ (τ.symm a.1)), a.2) = Ω.collar (Sum.inr a.1, a.2)
    rw [τ.apply_symm_apply]

end Canon.Manifold.HoledDisc
