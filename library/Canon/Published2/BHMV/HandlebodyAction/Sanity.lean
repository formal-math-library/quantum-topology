import Canon.Lemmas.Links2.BHMV.BallCollar
import Canon.Lemmas.Links2.BHMV.LinkOperator
import Canon.Lemmas.Links2.BHMV.SpaceSymmetry
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Skein.ChartBall
import Canon.Published2.BHMV.HandlebodyAction

/-!
# Tests for the operators of diffeomorphisms of standard handlebodies

The operators are unique and compose as the diffeomorphisms do, and an invertible one has the
operator of the inverse diffeomorphism as its inverse.  Every diffeomorphism that extends to space
has one.  They carry the operators of framed links of the boundary to such operators.  The half turn
of a handlebody gives an involution, and the diffeomorphisms of the ball give the identity.
-/

noncomputable section

namespace Published2.BHMV.HandlebodyActionSanity

open Set Function Export Skein Collar
open scoped Manifold ContDiff

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}
  {φ ψ : standardHandlebodies genera ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ standardHandlebodies genera}
  {T T' : Module.End R (StandardStateSpace genera R A)}

/-- The vector of every skein goes to that of its image. -/
theorem apply_skeinVector (h : IsHandlebodyOperator φ T)
    (u : SkeinModule (standardHandlebodiesOrientation genera) R A) :
    T (skeinVector genera R A u) = skeinVector genera R A
      (SkeinModule.map (standardHandlebodiesOrientation genera)
        (standardHandlebodiesOrientation genera) R A φ u) := by
  refine LinearMap.congr_fun (SkeinModule.hom_ext (standardHandlebodiesOrientation genera) R A
    (g := T.comp (skeinVector genera R A))
    (g' := (skeinVector genera R A).comp (SkeinModule.map _ _ R A φ)) fun L => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.map_mk φ.contMDiff φ.injective h.1]
  exact h.2 L _ (FramedLink.coe_map φ.contMDiff φ.injective h.1 L)

/-- A diffeomorphism of the handlebodies induces at most one endomorphism. -/
theorem unique (h : IsHandlebodyOperator φ T) (h' : IsHandlebodyOperator φ T') : T = T' := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := skeinVector_surjective genera R A v
  rw [apply_skeinVector h, apply_skeinVector h']

/-- The identity induces the identity. -/
theorem isHandlebodyOperator_refl_iff :
    IsHandlebodyOperator (Diffeomorph.refl (𝓡 3) (standardHandlebodies genera) ∞) T ↔ T = 1 := by
  have h1 : IsHandlebodyOperator (Diffeomorph.refl (𝓡 3) (standardHandlebodies genera) ∞)
      (1 : Module.End R (StandardStateSpace genera R A)) :=
    ⟨Manifold.Orientation.Preserves.id _, fun L L' h => by
      rw [FramedLink.ext (h.trans (image_id _))]
      rfl⟩
  exact ⟨fun h => unique h h1, fun h => h ▸ h1⟩

/-- A composite of diffeomorphisms induces the composite of the endomorphisms. -/
theorem isHandlebodyOperator_trans (h : IsHandlebodyOperator φ T) (h' : IsHandlebodyOperator ψ T') :
    IsHandlebodyOperator (φ.trans ψ) (T' * T) := by
  refine ⟨fun x => (h'.1 (φ x)).comp (h.1 x) (ψ.contMDiff.mdifferentiable (by simp) _)
    (φ.contMDiff.mdifferentiable (by simp) _), fun L L' hL => ?_⟩
  have hL' := FramedLink.coe_map φ.contMDiff φ.injective h.1 L
  rw [Module.End.mul_apply, h.2 L _ hL']
  refine h'.2 _ L' ?_
  rw [hL, hL', image_image]
  rfl

/-- **The automorphism.**  If an invertible endomorphism is induced by a diffeomorphism, then its
inverse is induced by the inverse diffeomorphism. -/
theorem isHandlebodyOperator_symm
    {T : StandardStateSpace genera R A ≃ₗ[R] StandardStateSpace genera R A}
    (h : IsHandlebodyOperator φ T.toLinearMap) :
    IsHandlebodyOperator φ.symm T.symm.toLinearMap := by
  refine ⟨h.1.diffeomorph_symm, fun L L' hL => ?_⟩
  refine T.symm_apply_eq.2 (h.2 L' L ?_).symm
  rw [hL, image_image]
  simp

/-- Test helper: a diffeomorphism that extends to space induces an endomorphism. -/
theorem exists_isHandlebodyOperator (R : Type*) [CommRing R] (A : Rˣ)
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΦ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) Φ)
    (hφ : ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = Φ x) :
    ∃ T : Module.End R (StandardStateSpace genera R A), IsHandlebodyOperator φ T := by
  have ho : (standardHandlebodiesOrientation genera).Preserves
      (standardHandlebodiesOrientation genera) φ :=
    Manifold.Orientation.preserves_restrictOpens_of_eq (Φ.contMDiff.of_le (by simp))
      (fun x => hΦ x) hφ
  refine ⟨(StandardStateSpace.radical genera R A).mapQ (StandardStateSpace.radical genera R A)
    (SkeinModule.map _ _ R A φ) fun u hu => map_mem_radical R A hΦ ho hφ hu, ho, fun L L' h => ?_⟩
  exact congrArg (skeinVector genera R A)
    (SkeinModule.map_mk_of_coe_eq φ.contMDiff φ.injective ho h)

/-- **Diffeomorphisms that extend to space.**  An orientation-preserving diffeomorphism of `ℝ³` that
restricts to a diffeomorphism of the standard handlebodies induces an automorphism. -/
theorem exists_linearEquiv
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΦ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) Φ)
    (hφ : ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = Φ x) :
    ∃ T : StandardStateSpace genera R A ≃ₗ[R] StandardStateSpace genera R A,
      IsHandlebodyOperator φ T.toLinearMap := by
  have hφ' : ∀ x, (φ.symm x : EuclideanSpace ℝ (Fin 3)) = Φ.symm x := fun x => by
    rw [← Φ.symm_apply_apply (φ.symm x : EuclideanSpace ℝ (Fin 3)), ← hφ, φ.apply_symm_apply]
  obtain ⟨T, hT⟩ := exists_isHandlebodyOperator R A hΦ hφ
  obtain ⟨T', hT'⟩ := exists_isHandlebodyOperator R A hΦ.diffeomorph_symm hφ'
  have h1 : T' * T = 1 := isHandlebodyOperator_refl_iff.1 (by
    simpa using isHandlebodyOperator_trans hT hT')
  have h2 : T * T' = 1 := isHandlebodyOperator_refl_iff.1 (by
    simpa using isHandlebodyOperator_trans hT' hT)
  exact ⟨LinearEquiv.ofLinearMap T T' h2 h1, hT⟩

/-- The vector of the handlebodies is fixed. -/
theorem apply_vacuum (h : IsHandlebodyOperator φ T) :
    T (StandardStateSpace.ofLink R A ∅) = StandardStateSpace.ofLink R A ∅ :=
  h.2 ∅ ∅ (by rw [FramedLink.coe_empty, image_empty])

/-- **The collar moves along.**  An automorphism of the state space induced by `φ` carries the
operator of a framed link of the boundary, along a collar `e`, to its operator along `φ ∘ e`. -/
theorem isLinkOperator_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*}
    [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] {oF : Manifold.Orientation I F}
    {e : F × ℝ → standardHandlebodies genera} {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {Z : Module.End R (StandardStateSpace genera R A)} (hZ : IsLinkOperator oF e L Z)
    {T : StandardStateSpace genera R A ≃ₗ[R] StandardStateSpace genera R A}
    (hT : IsHandlebodyOperator φ T.toLinearMap) :
    IsLinkOperator oF (φ ∘ e) L (T.toLinearMap * Z * T.symm.toLinearMap) := by
  have hφo := hT.1
  have hs := isHandlebodyOperator_symm hT
  refine ⟨⟨⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hZ.1.1.1 p) (φ.isLocalDiffeomorph _),
    φ.injective.comp hZ.1.1.2.1, fun p => (hφo (e p)).comp (hZ.1.1.2.2.1 p)
      (φ.contMDiff.mdifferentiable (by simp) _)
      (hZ.1.1.1.contMDiff.mdifferentiable (by simp) _), ?_⟩, ?_⟩, fun a K W ha hK hW => ?_⟩
  · rw [image_comp]
    exact φ.toHomeomorph.isClosedMap _ hZ.1.1.2.2.2
  · have h1 : (φ ∘ e '' {p | 0 < p.2})ᶜ = φ '' (e '' {p | 0 < p.2})ᶜ := by
      rw [image_comp]
      exact (image_compl_eq φ.bijective).symm
    rw [h1]
    exact hZ.1.2.image φ.continuous
  · have hinv : ∀ S : Set (standardHandlebodies genera), φ.symm '' (φ '' S) = S := fun S => by
      rw [image_image]
      simp
    have hK' := FramedLink.coe_map φ.symm.contMDiff φ.symm.injective hs.1 K
    have hW' := FramedLink.coe_map φ.symm.contMDiff φ.symm.injective hs.1 W
    have h1 := hZ.2 a (K.map φ.symm) (W.map φ.symm) ha (by
      rw [hK', ← hinv (e '' {q | a ≤ q.2}), ← image_comp φ e]
      exact (disjoint_image_iff φ.symm.injective).2 hK) (by
      rw [hW', hW, hK', image_union, image_comp, hinv])
    rw [Module.End.mul_apply, Module.End.mul_apply]
    refine (congrArg (fun v => T (Z v)) (hs.2 K _ hK')).trans ((congrArg T h1).trans ?_)
    refine hT.2 _ W ?_
    rw [hW', image_image]
    simp


/-! ### The half turn of a handlebody -/

/-- Test helper: the half turn of space about a line of the plane `y = 0`. -/
def halfTurn : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, -p 1, 1 - p 2]
  invFun p := !₂[p 0, -p 1, 1 - p 2]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i <;> simp <;> fun_prop
  contMDiff_invFun := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i <;> simp <;> fun_prop

/-- Test helper: the half turn in coordinates. -/
theorem halfTurn_apply (p : EuclideanSpace ℝ (Fin 3)) : halfTurn p = !₂[p 0, -p 1, 1 - p 2] := rfl

/-- Test helper: the half turn preserves orientation. -/
theorem preserves_halfTurn :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) halfTurn := by
  intro x
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h : HasFDerivAt halfTurn (LinearMap.toContinuousLinearMap
      (Matrix.toLpLin 2 2 (Matrix.diagonal ![(1 : ℝ), -1, -1]))) x := by
    have h1 := ((LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2
      (Matrix.diagonal ![(1 : ℝ), -1, -1]))).hasFDerivAt (x := x)).add_const !₂[(0 : ℝ), 0, 1]
    refine h1.congr_of_eventuallyEq (.of_forall fun p => ?_)
    rw [halfTurn_apply]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
    ring
  rw [h.fderiv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLpLin]
  simp [Fin.prod_univ_three]

/-- Test helper: the half turn preserves the standard handlebody of every genus. -/
theorem halfTurn_mem {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandlebodies [g]) :
    halfTurn p ∈ standardHandlebodies [g] := by
  obtain ⟨k, ⟨h0, h1⟩, h2, h3⟩ := hp
  obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
  have he : spacePlaneCoord (halfTurn p) = starRingEnd ℂ (spacePlaneCoord p) := rfl
  refine ⟨⟨0, Nat.one_pos⟩, ⟨?_, ?_⟩, ?_, fun j => ?_⟩
  · simp [halfTurn_apply] at h1 ⊢
    linarith
  · simp [halfTurn_apply] at h0 ⊢
    linarith
  · rwa [he, RCLike.norm_conj]
  · rw [he, ← RCLike.norm_conj]
    simpa [Complex.conj_ofNat] using h3 j

/-- The half turn of a standard handlebody. -/
def handlebodyHalfTurn (g : ℕ) :
    standardHandlebodies [g] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ standardHandlebodies [g] where
  toFun p := ⟨halfTurn p, halfTurn_mem p.2⟩
  invFun p := ⟨halfTurn p, halfTurn_mem p.2⟩
  left_inv p := Subtype.ext (halfTurn.left_inv p)
  right_inv p := Subtype.ext (halfTurn.left_inv p)
  contMDiff_toFun := Manifold.contMDiff_opens_iff.2 (halfTurn.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := Manifold.contMDiff_opens_iff.2 (halfTurn.contMDiff.comp contMDiff_subtype_val)

/-- **The half turn.**  The half turn of the standard handlebody of any genus, which takes each hole
to itself, induces an involution of the state space. -/
theorem exists_halfTurn (g : ℕ) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ T : Module.End R (StandardStateSpace [g] R A),
      IsHandlebodyOperator (handlebodyHalfTurn g) T ∧ T * T = 1 := by
  obtain ⟨T, hT⟩ := exists_isHandlebodyOperator R A (φ := handlebodyHalfTurn g) preserves_halfTurn
    fun _ => rfl
  refine ⟨T, hT, isHandlebodyOperator_refl_iff.1 ?_⟩
  have h := isHandlebodyOperator_trans hT hT
  rwa [show (handlebodyHalfTurn g).trans (handlebodyHalfTurn g) = Diffeomorph.refl (𝓡 3) _ ∞ from
    Diffeomorph.ext (handlebodyHalfTurn g).left_inv] at h

/-! ### The ball -/

/-- Test helper: every framed link of the ball has the class of a multiple of the empty link. -/
theorem exists_mk_eq_smul (R : Type*) [CommRing R] (A : Rˣ)
    (L : FramedLink (𝓡 3) (standardHandlebodies [0])) :
    ∃ c : R, SkeinModule.mk (standardHandlebodiesOrientation [0]) R A L =
      c • SkeinModule.mk (standardHandlebodiesOrientation [0]) R A ∅ := by
  have hr : range ballDiffeomorph = univ := ballDiffeomorph.surjective.range_eq
  exact SkeinModule.exists_smul_mk_of_leftInverse (standardHandlebodies [0]) R A
    ballDiffeomorph.contMDiff (g := ballDiffeomorph.symm)
    (fun q => ballDiffeomorph.symm.contMDiff.mdifferentiable (by simp) _)
    ballDiffeomorph.symm_apply_apply (K := L) (S := ∅)
    (by rw [hr, inter_univ]; exact L.isCompact_coe.isClosed)
    (by rw [hr, sdiff_univ, FramedLink.coe_empty])

/-- **The ball.**  An orientation-preserving diffeomorphism of the standard handlebody of genus zero
induces the identity. -/
theorem isHandlebodyOperator_ball_iff
    {φ : standardHandlebodies [0] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ standardHandlebodies [0]}
    {T : Module.End R (StandardStateSpace [0] R A)} :
    IsHandlebodyOperator φ T ↔ (standardHandlebodiesOrientation [0]).Preserves
      (standardHandlebodiesOrientation [0]) φ ∧ T = 1 := by
  have h1 :
      (standardHandlebodiesOrientation [0]).Preserves (standardHandlebodiesOrientation [0]) φ →
      IsHandlebodyOperator φ (1 : Module.End R (StandardStateSpace [0] R A)) := fun hφ => by
    refine ⟨hφ, fun L L' hL => ?_⟩
    obtain ⟨c, hc⟩ := exists_mk_eq_smul R A L
    have h := congrArg (SkeinModule.map (standardHandlebodiesOrientation [0])
      (standardHandlebodiesOrientation [0]) R A φ) hc
    rw [map_smul, SkeinModule.map_mk_of_coe_eq φ.contMDiff φ.injective hφ hL,
      SkeinModule.map_mk φ.contMDiff φ.injective hφ, FramedLink.map_empty] at h
    exact congrArg (skeinVector [0] R A) (hc.trans h.symm)
  exact ⟨fun h => ⟨h.1, unique h (h1 h.1)⟩, fun h => h.2 ▸ h1 h.1⟩

/-- At `A = 2` over `ℚ` the orientation-preserving diffeomorphisms of the ball fix its vectors. -/
theorem isHandlebodyOperator_ball_two :
    ∀ φ : standardHandlebodies [0] ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ standardHandlebodies [0],
      (standardHandlebodiesOrientation [0]).Preserves (standardHandlebodiesOrientation [0]) φ →
      IsHandlebodyOperator φ
        (1 : Module.End ℚ (StandardStateSpace [0] ℚ (Units.mk0 2 two_ne_zero))) :=
  fun _ hφ => isHandlebodyOperator_ball_iff.2 ⟨hφ, rfl⟩

end Published2.BHMV.HandlebodyActionSanity

end
