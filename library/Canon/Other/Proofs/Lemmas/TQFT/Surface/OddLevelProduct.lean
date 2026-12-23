import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleInvolution
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelEnds

/-!
# The product near the zeros of an odd function

Let an orientation-reversing free involution of an oriented surface turn a function with regular
interior zeros into its negative. Near the zeros the surface is the product of circles and an
interval of values, in which the involution negates the value and either exchanges two circles
with equal parameters or is the half turn of one circle.

## Main definitions

* `foldTurn σ i`: the rotation by which the involution `σ` of the circles acts on the `i`-th.

## Main results

* `exists_oddLevelProduct`.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.TQFT

/-- The rotation on the `i`-th circle: the half turn if it is paired with itself. -/
def foldTurn {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Circle :=
  if σ i = i then Circle.exp π else 1

theorem exp_pi_mul_self : Circle.exp π * Circle.exp π = 1 := by
  rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

theorem foldTurn_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    foldTurn σ i * foldTurn σ i = 1 := by
  rw [foldTurn]
  split_ifs
  exacts [exp_pi_mul_self, one_mul 1]

theorem foldTurn_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    foldTurn σ (σ i) = foldTurn σ i := by
  simp only [foldTurn, σ.injective.eq_iff]

/-- The direction of a number turned is the direction turned. -/
theorem exp_arg_circle_mul (c : Circle) {z : ℂ} (hz : z ≠ 0) :
    Circle.exp (Complex.arg ((c : ℂ) * z)) = c * Circle.exp (Complex.arg z) := by
  refine Subtype.ext ?_
  rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_exp]
  have h1 := Complex.norm_mul_exp_arg_mul_I ((c : ℂ) * z)
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [norm_mul, Circle.norm_coe, one_mul] at h1
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) ?_
  rw [h1]
  linear_combination -(c : ℂ) * h2

/-- Turning the second of two vectors round makes a positive pair negative. -/
theorem preservesOrientation_planeMap_neg_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {w u : E}
    {o : Orientation ℝ E (Fin (finrank ℝ E))}
    (h : PreservesOrientation (planeMap w u).toLinearMap
      (prodOrientation realOrientation realOrientation) o) :
    PreservesOrientation (planeMap w (-u)).toLinearMap
      (prodOrientation realOrientation realOrientation) (-o) := by
  have hneg : PreservesOrientation (LinearEquiv.neg ℝ).toLinearMap realOrientation
      (-realOrientation) :=
    (preservesOrientation_or_neg (LinearEquiv.neg ℝ).bijective realOrientation
      realOrientation).resolve_left fun hn => by
      rw [preservesOrientation_self_iff_det_pos, LinearMap.det_ring] at hn
      norm_num at hn
  have hd := (preservesOrientation_id realOrientation).prodMap hneg
  rw [prodOrientation_neg_right] at hd
  have hc := hd.comp (preservesOrientation_neg_iff.2 h)
  convert hc using 1
  exact LinearMap.ext fun p => by simp

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {g : W.carrier → ℝ}
  (τ : W.carrier ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ W.carrier)

/-- A curve followed positively by the increase of an odd function is still so after an
orientation-reversing involution. -/
theorem preservesOrientation_planeMap_comp (hg : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ g)
    (hinv : ∀ x, τ (τ x) = x) (hrev : IsOrientationReversing W.orientation W.orientation τ)
    (hodd : ∀ x, g (τ x) = -g x) {γ : ℝ → W.carrier} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (collarModel 1) γ s)
    (hpos : ∀ u, 0 < differential (collarModel 1) 𝓘(ℝ, ℝ) g (γ s) u →
      PreservesOrientation (planeMap (differential 𝓘(ℝ, ℝ) (collarModel 1) γ s 1) u).toLinearMap
        (prodOrientation realOrientation realOrientation) (W.orientation.orient (γ s)))
    {u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hu : 0 < differential (collarModel 1) 𝓘(ℝ, ℝ) g (τ (γ s)) u) :
    PreservesOrientation
      (planeMap (differential 𝓘(ℝ, ℝ) (collarModel 1) (τ ∘ γ) s 1) u).toLinearMap
      (prodOrientation realOrientation realOrientation) (W.orientation.orient (τ (γ s))) := by
  have hτ : ∀ x, MDifferentiableAt (collarModel 1) (collarModel 1) τ x :=
    fun x => τ.mdifferentiable (by simp) x
  set p := γ s
  set B := differential (collarModel 1) (collarModel 1) τ (τ p)
  set A := differential (collarModel 1) (collarModel 1) τ p
  have hAB : A (B u) = u := by
    have h := differential_comp (g := τ) (f := τ) (x := τ p) (hτ _) (hτ _)
    rw [hinv, show (τ ∘ τ : W.carrier → W.carrier) = id from funext hinv] at h
    refine (DFunLike.congr_fun h u).symm.trans ?_
    rw [show differential (collarModel 1) (collarModel 1) (id : W.carrier → _) (τ p) =
      ContinuousLinearMap.id ℝ _ from mfderiv_id]
    rfl
  have hgB : differential (collarModel 1) 𝓘(ℝ, ℝ) g p (B u) =
      -differential (collarModel 1) 𝓘(ℝ, ℝ) g (τ p) u := by
    have h := differential_comp (g := g) (f := τ) (x := τ p)
      (hg.mdifferentiable (by simp) _) (hτ _)
    rw [hinv, show g ∘ τ = -g from funext hodd] at h
    refine (DFunLike.congr_fun h u).symm.trans ?_
    rw [show differential (collarModel 1) 𝓘(ℝ, ℝ) (-g) (τ p) =
      -differential (collarModel 1) 𝓘(ℝ, ℝ) g (τ p) from
        ((hg.mdifferentiable (by simp) (τ p)).hasMFDerivAt.neg).mfderiv]
    rfl
  have h1 := (hpos (-B u) (by rw [map_neg, hgB, neg_neg]; exact hu)).comp (hrev p)
  have h2 : PreservesOrientation
      (planeMap (differential 𝓘(ℝ, ℝ) (collarModel 1) (τ ∘ γ) s 1) (-u)).toLinearMap
      (prodOrientation realOrientation realOrientation) (-W.orientation.orient (τ p)) := by
    rw [differential_comp (hτ _) hγ]
    refine Eq.mp ?_ h1
    refine congrArg (fun L => PreservesOrientation L _ _) (LinearMap.ext fun q => Eq.symm ?_)
    show q.1 • A (differential 𝓘(ℝ, ℝ) (collarModel 1) γ s 1) + q.2 • -u =
      A (q.1 • differential 𝓘(ℝ, ℝ) (collarModel 1) γ s 1 + q.2 • -B u)
    rw [map_add, map_smul, map_smul, map_neg, hAB]
  have h3 := preservesOrientation_planeMap_neg_right h2
  rw [neg_neg] at h3
  exact cast (congrArg (PreservesOrientation _ _) (neg_neg (W.orientation.orient (τ p)))) h3

/-- Near the regular interior zeros of a function which a free orientation-reversing involution
negates, the surface is a product in which the involution acts by half turns and exchanges. -/
theorem exists_oddLevelProduct (hg : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ g)
    (hint : ∀ x, g x = 0 → (collarModel 1).IsInteriorPoint x)
    (hreg : ∀ x, g x = 0 → ¬IsCriticalPoint (collarModel 1) g x)
    (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x)
    (hrev : IsOrientationReversing W.orientation W.orientation τ)
    (hodd : ∀ x, g (τ x) = -g x) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)) (δ : ℝ)
        (P : LevelProduct W g (circlePower n).manifold (-δ) δ),
      0 < δ ∧ (∀ i, σ (σ i) = i) ∧ ∀ i z, ∀ t ∈ Ioo (-δ) δ,
        τ (P.toFun (circlePowerIncl n i z, t)) =
          P.toFun (circlePowerIncl n (σ i) (foldTurn σ i * z), -t) := by
  obtain ⟨n, j, hj, hjinj, hjc, hjsurj, hjor⟩ := exists_levelCircles (by simp) W.orientation hg
    (isClosed_singleton.preimage hg.continuous).isCompact hint hreg
  have hinj : ∀ i, Injective (j i) := fun i z z' h =>
    congrArg Prod.snd (hjinj (a₁ := (i, z)) (a₂ := (i, z')) h)
  have hvel : ∀ i s u, 0 < differential (collarModel 1) 𝓘(ℝ, ℝ) g (j i (Circle.exp s)) u →
      Bijective (planeMap (differential 𝓘(ℝ, ℝ) (collarModel 1)
        (fun t => j i (Circle.exp t)) s 1) u) :=
    fun i s u hu => (hjor i s u hu).bijective
  choose V θ hV hjV hθj hVi hVl using fun i =>
    exists_levelCoordinates hg hint hreg (hj i) (hinj i) (hjc i) (hvel i)
  have hθs : ∀ i, ∀ y ∈ V i, ContMDiffAt (collarModel 1) (𝓡 1) ∞ (θ i) y := fun i y hy =>
    contMDiff_fst.contMDiffAt.comp y (hVl i y hy).contMDiffAt
  -- the circles are carried to circles
  have hτ0 : ∀ i z, g (τ (j i z)) = 0 := fun i z => by rw [hodd, hjc, neg_zero]
  have hσ : ∀ i, ∃ k, ∀ z, τ (j i z) ∈ range (j k) := by
    intro i
    obtain ⟨k, w, hw⟩ := hjsurj _ (hτ0 i 1)
    refine ⟨k, fun z => ?_⟩
    set A : Fin n → Set Circle := fun k => (τ ∘ j i) ⁻¹' range (j k)
    have hA : ∀ k, IsClosed (A k) := fun k => (isCompact_range (hj k).continuous).isClosed.preimage
      (τ.continuous.comp (hj i).continuous)
    have hop : (A k)ᶜ = ⋃ k' ∈ {k' | k' ≠ k}, A k' := by
      ext z
      simp only [A, mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop, comp_apply]
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨k', w', hw'⟩ := hjsurj _ (hτ0 i z)
        exact ⟨k', fun e => h (e ▸ ⟨w', hw'⟩), w', hw'⟩
      · rintro ⟨k', hne, w', hw'⟩ ⟨w'', hw''⟩
        exact hne (congrArg Prod.fst (hjinj (a₁ := (k', w')) (a₂ := (k, w''))
          (hw'.trans hw''.symm)))
    have hcl : IsClosed (A k)ᶜ := hop ▸ (toFinite _).isClosed_biUnion fun k' _ => hA k'
    exact (IsClopen.eq_univ ⟨hA k, isClosed_compl_iff.1 hcl⟩ ⟨1, w, hw⟩).ge (mem_univ z)
  choose σ₀ hσ₀ using hσ
  set ν : Fin n → Circle → Circle := fun i z => θ (σ₀ i) (τ (j i z))
  have hν : ∀ i z, τ (j i z) = j (σ₀ i) (ν i z) := fun i z => by
    obtain ⟨w, hw⟩ := hσ₀ i z
    simp only [ν, ← hw, hθj]
  have hσσ : ∀ i, σ₀ (σ₀ i) = i := fun i => by
    have h : τ (j (σ₀ i) (ν i 1)) = j i 1 := by rw [← hν, hinv]
    rw [hν] at h
    exact congrArg Prod.fst (hjinj (a₁ := (σ₀ (σ₀ i), ν (σ₀ i) (ν i 1))) (a₂ := (i, 1)) h)
  set σ : Equiv.Perm (Fin n) := ⟨σ₀, σ₀, hσσ, hσσ⟩
  have hσσ' : ∀ i, σ (σ i) = i := hσσ
  have hνσ : ∀ i z, ν (σ i) (ν i z) = z := fun i z => by
    have h : τ (j (σ₀ i) (ν i z)) = j i z := by rw [← hν, hinv]
    rw [hν, hσσ] at h
    exact hinj i h
  have hνs : ∀ i, ContMDiff (𝓡 1) (𝓡 1) ∞ (ν i) := fun i z =>
    (hθs (σ₀ i) _ (hjV _ (hσ₀ i z))).comp z ((τ.contMDiff.comp (hj i)).contMDiffAt)
  set νd : Fin n → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle := fun i =>
    { toFun := ν i
      invFun := ν (σ i)
      left_inv := hνσ i
      right_inv := fun z => by
        have h := hνσ (σ i) z
        rwa [hσσ'] at h
      contMDiff_toFun := hνs i
      contMDiff_invFun := hνs _ }
  have hνo : ∀ i, IsOrientationPreserving circleOrientation circleOrientation (ν i) := by
    intro i z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨s', hs'⟩ := Circle.exp_surjective (ν i (Circle.exp s))
    have hexp : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t := fun t =>
      contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero
    have hjd : ∀ k w, MDifferentiableAt (𝓡 1) (collarModel 1) (j k) w :=
      fun k => (hj k).mdifferentiable (by simp)
    have hνd : ∀ w, MDifferentiableAt (𝓡 1) (𝓡 1) (ν i) w := (hνs i).mdifferentiable (by simp)
    set e' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s'
    set N := differential (𝓡 1) (𝓡 1) (ν i) (Circle.exp s)
    set e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := differential 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s
    obtain ⟨a, ha⟩ := (isOrientationPreserving_circleExp s').bijective.2 (N (e 1))
    change e' a = N (e 1) at ha
    have ha' : N (e 1) = a • e' 1 := by rw [← ha, ← map_smul, smul_eq_mul, mul_one]
    set J := differential (𝓡 1) (collarModel 1) (j (σ₀ i)) (ν i (Circle.exp s))
    have hw' : differential 𝓘(ℝ, ℝ) (collarModel 1) (fun t => j (σ₀ i) (Circle.exp t)) s' 1 =
        J (e' 1) := by
      rw [show (fun t => j (σ₀ i) (Circle.exp t)) = j (σ₀ i) ∘ Circle.exp from rfl,
        differential_comp (hjd _ _) (hexp _), hs']
      rfl
    have hw : differential 𝓘(ℝ, ℝ) (collarModel 1) (τ ∘ fun t => j i (Circle.exp t)) s 1 =
        a • J (e' 1) := by
      rw [show (τ ∘ fun t => j i (Circle.exp t)) = (j (σ₀ i) ∘ ν i) ∘ Circle.exp from
          funext fun t => hν i _,
        differential_comp ((hjd _ _).comp _ (hνd _)) (hexp _),
        differential_comp (hjd _ _) (hνd _), ← map_smul, ← ha']
      rfl
    obtain ⟨u, hu⟩ : ∃ u, differential (collarModel 1) 𝓘(ℝ, ℝ) g
        (j (σ₀ i) (ν i (Circle.exp s))) u = 1 := by
      have h0 : (differential (collarModel 1) 𝓘(ℝ, ℝ) g
          (j (σ₀ i) (ν i (Circle.exp s)))).toLinearMap ≠ 0 := fun h =>
        hreg _ (hjc _ _) ⟨hg.mdifferentiable (by simp) _, ContinuousLinearMap.coe_injective h⟩
      exact LinearMap.surjective_iff_ne_zero.2 h0 1
    have hu0 : 0 < differential (collarModel 1) 𝓘(ℝ, ℝ) g
        (j (σ₀ i) (ν i (Circle.exp s))) u := hu.symm ▸ one_pos
    have h1 := hjor (σ₀ i) s' u (by rw [hs']; exact hu0)
    rw [hw', hs'] at h1
    have h2 := preservesOrientation_planeMap_comp τ hg hinv hrev hodd
      (γ := fun t => j i (Circle.exp t)) (s := s) (u := u) ((hjd _ _).comp s (hexp s))
      (hjor i s) (by rw [hν]; exact hu0)
    rw [hw, hν] at h2
    obtain ⟨α, -, -, hα⟩ := exists_areaForm (show finrank ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 by simp)
      (W.orientation.orient (j (σ₀ i) (ν i (Circle.exp s))))
    have hapos : 0 < a := by
      have h3 := (hα _ _).1 h2
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
      exact (pos_iff_pos_of_mul_pos h3).2 ((hα _ _).1 h1)
    refine PreservesOrientationAt.of_comp_right (f := Circle.exp)
      (isOrientationPreserving_circleExp s) ?_ (hνd _) (hexp s)
    have hscale : PreservesOrientation ((a • ContinuousLinearMap.id ℝ ℝ).toLinearMap)
        realOrientation realOrientation := by
      rw [preservesOrientation_self_iff_det_pos, LinearMap.det_ring]
      simpa using hapos
    have h4 := hscale.comp (isOrientationPreserving_circleExp s')
    show PreservesOrientation (differential 𝓘(ℝ, ℝ) (𝓡 1) (ν i ∘ Circle.exp) s).toLinearMap
      realOrientation (circleOrientation.orient (ν i (Circle.exp s)))
    rw [← hs']
    refine Eq.mp ?_ h4
    rw [differential_comp (hνd _) (hexp s)]
    refine congrArg (fun L => PreservesOrientation L _ _) (LinearMap.ext fun r => Eq.symm ?_)
    show N (e r) = e' (a * r)
    rw [show N (e r) = r • N (e 1) by rw [← map_smul, ← map_smul, smul_eq_mul, mul_one],
      ha', smul_smul, ← map_smul]
    simp [mul_comm]
  -- parameters in which the involution is standard
  have hh : ∀ i, σ i = i → ∃ h : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation h ∧
        ∀ z, h (ν i z) = Circle.exp π * h z := fun i hi => by
    refine exists_conj_halfTurn (νd i).isLocalDiffeomorph (hνo i) (fun z => ?_) fun z h => ?_
    · have := hνσ i z
      rwa [hi] at this
    · exact hfree (j i z) (by rw [hν, h]; exact congrArg (j · z) hi)
  have hh' : ∀ i, ∃ h : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      IsOrientationPreserving circleOrientation circleOrientation h ∧
        (σ i = i → ∀ z, h (ν i z) = Circle.exp π * h z) := fun i => by
    by_cases hi : σ i = i
    · obtain ⟨h, hho, hhν⟩ := hh i hi
      exact ⟨h, hho, fun _ => hhν⟩
    · exact ⟨Diffeomorph.refl (𝓡 1) Circle ∞, isOrientationPreserving_id _, fun h => absurd h hi⟩
  choose h hho hhν using hh'
  set k : Fin n → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle := fun i =>
    if σ i = i then h i else if σ i < i then νd i else Diffeomorph.refl (𝓡 1) Circle ∞
  have hko : ∀ i, IsOrientationPreserving circleOrientation circleOrientation (k i) := fun i => by
    simp only [k]
    split_ifs
    exacts [hho i, hνo i, isOrientationPreserving_id _]
  have hkν : ∀ i z, k (σ i) (ν i z) = foldTurn σ i * k i z := fun i z => by
    simp only [k, foldTurn, hσσ']
    by_cases hi : σ i = i
    · simp only [hi, if_true]
      exact hhν i hi z
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · simp only [if_neg hi, if_neg (Ne.symm hi), if_neg hlt.asymm, if_pos hlt, one_mul]
      rfl
    · simp only [if_neg hi, if_neg (Ne.symm hi), if_pos hlt, if_neg hlt.asymm, one_mul]
      exact hνσ i z
  -- angles exchanged by the involution
  set φ : Fin n → W.carrier → ℂ := fun i y => (k i (θ i y) : ℂ)
  set c : Fin n → ℂ := fun i => (foldTurn σ i : ℂ)
  have hcc : ∀ i, c i * c i = 1 := fun i => by
    rw [← Circle.coe_mul, foldTurn_mul_self, Circle.coe_one]
  set G : Fin n → W.carrier → ℂ := fun i y => φ i y + c i * φ (σ i) (τ y)
  have hGτ : ∀ i y, G (σ i) (τ y) = c i * G i y := fun i y => by
    simp only [G, c, hσσ', hinv, foldTurn_apply]
    linear_combination -(φ (σ i) (τ y)) * hcc i
  have hGj : ∀ i z, G i (j i z) = (2 : ℝ) * (k i z : ℂ) := fun i z => by
    simp only [G, φ, hν, show σ₀ i = σ i from rfl, hθj, hkν, Circle.coe_mul]
    push_cast
    linear_combination (k i z : ℂ) * hcc i
  set ψ : Fin n → W.carrier → Circle := fun i y => Circle.exp (Complex.arg (G i y))
  have hψj : ∀ i z, ψ i (j i z) = k i z := fun i z => by
    simp only [ψ, hGj]
    rw [Complex.arg_real_mul _ two_pos, Circle.exp_arg]
  set O : Fin n → Set W.carrier := fun i => V i ∩ τ ⁻¹' V (σ i)
  have hO : ∀ i, IsOpen (O i) := fun i => (hV i).inter ((hV _).preimage τ.continuous)
  have hφs : ∀ i, ∀ y ∈ V i, ContMDiffAt (collarModel 1) 𝓘(ℝ, ℂ) ∞ (φ i) y := fun i y hy => by
    have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact (contMDiff_coe_sphere.comp (k i).contMDiff).contMDiffAt.comp y (hθs i y hy)
  have hGs : ∀ i, ∀ y ∈ O i, ContMDiffAt (collarModel 1) 𝓘(ℝ, ℂ) ∞ (G i) y := fun i y hy =>
    (hφs i y hy.1).add (((ContinuousLinearMap.mul ℝ ℂ (c i)).contMDiff.contMDiffAt).comp y
      ((hφs (σ i) _ hy.2).comp y τ.contMDiff.contMDiffAt))
  set U : Fin n → Set W.carrier := fun i => O i ∩ G i ⁻¹' {0}ᶜ
  have hU : ∀ i, IsOpen (U i) := fun i =>
    ContinuousOn.isOpen_inter_preimage
      (fun y hy => (hGs i y hy).continuousAt.continuousWithinAt) (hO i) isOpen_compl_singleton
  have hjU : ∀ i, range (j i) ⊆ U i := by
    rintro i _ ⟨z, rfl⟩
    refine ⟨⟨hjV i ⟨z, rfl⟩, hjV (σ i) (hσ₀ i z)⟩, ?_⟩
    rw [mem_preimage, hGj]
    simp
  set θ' : Fin n → W.carrier → Circle := fun i y => (k i).symm (ψ i y)
  have hθ's : ∀ i, ContMDiffOn (collarModel 1) (𝓡 1) ∞ (θ' i) (U i) := fun i y hy =>
    (((k i).symm.contMDiff.contMDiffAt).comp y
      ((contMDiffAt_circleExp_arg hy.2).comp y (hGs i y hy.1))).contMDiffWithinAt
  have hθ'j : ∀ i z, θ' i (j i z) = z := fun i z => by
    simp only [θ', hψj]
    exact (k i).symm_apply_apply z
  choose V' hV' hjV' hV'i hV'l using fun i => exists_levelCoordinates_of_angle hg hint hreg (hj i)
    (hjc i) (hvel i) (hU i) (hjU i) (hθ's i) (hθ'j i)
  set T : Fin n → Set W.carrier := fun i => V' i ∩ τ ⁻¹' V' (σ i) ∩ U i
  obtain ⟨δ, hδ, hP⟩ := exists_levelProduct_of_coordinates hg hj hjinj hjc hjsurj hjor
    (V := T) (θ := θ') (fun i => ((hV' i).inter ((hV' _).preimage τ.continuous)).inter (hU i))
    (fun i => by
      rintro _ ⟨z, rfl⟩
      exact ⟨⟨hjV' i ⟨z, rfl⟩, hjV' (σ i) (hσ₀ i z)⟩, hjU i ⟨z, rfl⟩⟩)
    hθ'j (fun i => (hV'i i).mono fun y hy => hy.1.1) fun i y hy => hV'l i y hy.1.1
  rw [zero_sub, zero_add] at hP
  obtain ⟨P₀, hP₀⟩ := hP
  set κ : Fin n → Circle → (circlePower n).manifold.carrier :=
    fun i z => circlePowerIncl n i ((k i).symm z)
  have hκ : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (κ i) := fun i z =>
    ((k i).symm.isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorph_circlePowerIncl n i _)
  have hκo : ∀ i, IsOrientationPreserving circleOrientation (circlePower n).manifold.orientation
      (κ i) := fun i =>
    (isOrientationPreserving_circlePowerIncl n i).comp (hko i).symm_diffeomorph
      ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp))
      ((k i).symm.mdifferentiable (by simp))
  have hκb : Bijective (circlePowerMap n κ) := by
    refine ⟨circlePowerMap_injective fun p q hpq => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (circlePowerIncl_injective n
        (a₁ := (p.1, (k p.1).symm p.2)) (a₂ := (q.1, (k q.1).symm q.2)) hpq)
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨q₁, q₂⟩ := q
      dsimp only at h1
      subst h1
      exact Prod.ext rfl ((k p₁).symm.injective h2)
    · obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl y
      exact ⟨circlePowerIncl n i (k i z), by simp [κ, circlePowerMap_incl]⟩
  obtain ⟨P, hPeq⟩ := P₀.exists_comp ((isLocalDiffeomorph_circlePowerMap hκ).diffeomorphOfBijective
    hκb) (isOrientationPreserving_circlePowerMap hκ hκo)
  have hPi : ∀ i z t, P.toFun (circlePowerIncl n i z, t) =
      P₀.toFun (circlePowerIncl n i ((k i).symm z), t) := fun i z t => by
    rw [hPeq]
    exact congrArg (fun x => P₀.toFun (x, t)) (circlePowerMap_incl κ i z)
  refine ⟨n, σ, δ, P, hδ, hσσ', fun i z t ht => ?_⟩
  rw [hPi, hPi]
  set y := P₀.toFun (circlePowerIncl n i ((k i).symm z), t)
  obtain ⟨hy, hyθ⟩ := hP₀ i ((k i).symm z) t ht
  have ht' : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hy', hyθ'⟩ := hP₀ (σ i) ((k (σ i)).symm (foldTurn σ i * z)) (-t) ht'
  refine hV'i (σ i) hy.1.2 hy'.1.1 (Prod.ext (Eq.trans ?_ hyθ'.symm) ?_)
  · have hψy : ψ i y = z := (k i).symm.injective hyθ
    show (k (σ i)).symm (ψ (σ i) (τ y)) = _
    refine congrArg (k (σ i)).symm ?_
    show Circle.exp (Complex.arg (G (σ i) (τ y))) = _
    rw [hGτ, exp_arg_circle_mul _ hy.2.2]
    exact congrArg (foldTurn σ i * ·) hψy
  · show g (τ y) = g _
    rw [hodd, P₀.apply_toFun _ ⟨mem_univ _, ht⟩, P₀.apply_toFun _ ⟨mem_univ _, ht'⟩]

end Canon.TQFT
