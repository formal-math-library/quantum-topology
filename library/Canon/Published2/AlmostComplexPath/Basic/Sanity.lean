/-
Tests for the pullback, the homotopies and the infinitesimal perturbations of paths of almost
complex structures.
-/
import Canon.FloerAnalysis.Continuation.Sanity
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.Links2.ShearedFamily
import Canon.Published2.AlmostComplexPath.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for paths of almost complex structures

* The pullback: the diffeomorphism is holomorphic from the pulled back path to the given one, and
  no other path has this property; it carries holomorphic disks to holomorphic disks.  On the plane
  the pullbacks of multiplication by `i` along conjugation and along a shear are computed.
* Homotopies: they can be run backwards; on a symmetric product those through nearly symmetric
  structures are the official families over the strip.  On the plane multiplication by `i` is
  joined to a sheared structure, and it is not joined to multiplication by `-i`.
* Infinitesimal perturbations: they are the velocities of curves of almost complex structures.  On
  the plane conjugation is one for multiplication by `i`, and multiplication by `i` is none.
-/

namespace Published2.AlmostComplexPath.Sanity

open Set HeegaardFloer HeegaardFloer.ShearedStructure FloerAnalysis
open FloerAnalysis.ContinuationSanity
open scoped Manifold ContDiff

section General

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X']
  [ChartedSpace H' X'] [TopologicalSpace X''] [ChartedSpace H'' X'']

/-! ### The pullback -/

/-- The diffeomorphism is holomorphic from the pulled back path to the path. -/
theorem mfderiv_pullback (φ : X ≃ₘ⟮I, I'⟯ X')
    (J : ℝ → ∀ y : X', TangentSpace I' y →L[ℝ] TangentSpace I' y) (s : ℝ) (x : X)
    (v : TangentSpace I x) :
    mfderiv I I' φ x (pullback φ J s x v) = J s (φ x) (mfderiv I I' φ x v) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _

/-- It is the only path with this property. -/
theorem eq_pullback_iff (φ : X ≃ₘ⟮I, I'⟯ X')
    (J : ℝ → ∀ y : X', TangentSpace I' y →L[ℝ] TangentSpace I' y)
    (K : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) :
    K = pullback φ J ↔ ∀ s x v, mfderiv I I' φ x (K s x v) = J s (φ x) (mfderiv I I' φ x v) := by
  refine ⟨fun h => h ▸ mfderiv_pullback φ J, fun h => ?_⟩
  funext s x
  ext v
  exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
    ((h s x v).trans (mfderiv_pullback φ J s x v).symm)

/-- A disk is holomorphic for the pullback exactly when its image is holomorphic. -/
theorem isHolomorphicDisk_pullback_iff {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    (φ : X ≃ₘ⟮I, I⟯ Y) (J : ℝ → ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    IsHolomorphicDisk I (pullback φ J) u ↔
      IsHolomorphicDisk I J ((φ.toHomeomorph : C(X, Y)).comp u) :=
  (ModuliTransport.isHolomorphicDisk_comp_iff (mfderiv_pullback φ J)).symm

/-- Pulling back along the identity changes nothing. -/
theorem pullback_refl (J : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x) :
    pullback (Diffeomorph.refl I X ∞) J = J := by
  refine ((eq_pullback_iff _ _ _).2 fun s x v => ?_).symm
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- The pullback along a composite is the pullback of the pullback. -/
theorem pullback_trans (φ : X ≃ₘ⟮I, I'⟯ X') (ψ : X' ≃ₘ⟮I', I''⟯ X'')
    (J : ℝ → ∀ y : X'', TangentSpace I'' y →L[ℝ] TangentSpace I'' y) :
    pullback (φ.trans ψ) J = pullback φ (pullback ψ J) := by
  refine ((eq_pullback_iff _ _ _).2 fun s x v => ?_).symm
  have h : mfderiv I I'' (φ.trans ψ) x = (mfderiv I' I'' ψ (φ x)).comp (mfderiv I I' φ x) :=
    mfderiv_comp x (ψ.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _)
  rw [h]
  exact (congrArg _ (mfderiv_pullback φ _ s x v)).trans (mfderiv_pullback ψ J s (φ x) _)

variable [IsManifold I ∞ X] [IsManifold I' ∞ X']

/-- The pullback of a path of almost complex structures is one. -/
theorem isAlmostComplexPath_pullback (φ : X ≃ₘ⟮I, I'⟯ X')
    {J : ℝ → ∀ y : X', TangentSpace I' y →L[ℝ] TangentSpace I' y} (hJ : IsAlmostComplexPath I' J) :
    IsAlmostComplexPath I (pullback φ J) := by
  constructor
  · intro s hs x v
    refine (φ.mfderivToContinuousLinearEquiv (by simp) x).injective ?_
    refine (mfderiv_pullback φ J s x _).trans ?_
    refine (congrArg _ (mfderiv_pullback φ J s x v)).trans ((hJ.1 s hs _ _).trans ?_)
    exact (map_neg (mfderiv I I' φ x) v).symm
  · have hinv : ∀ w : TangentBundle I X, tangentMap I' I φ.symm (tangentMap I I' φ w) = w := by
      intro w
      rw [← tangentMap_comp_at w (φ.symm.mdifferentiable (by simp) _)
        (φ.mdifferentiable (by simp) _), show φ.symm ∘ φ = id from funext φ.symm_apply_apply,
        tangentMap_id, id]
    have h1 := (φ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
      (hJ.2.comp (s := Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (TangentBundle I X)))
        (contMDiff_fst.prodMk ((φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
          contMDiff_snd)).contMDiffOn fun a ha => ⟨ha.1, trivial⟩)
    refine h1.congr fun a _ => (hinv _).symm.trans (congrArg _ ?_)
    exact congrArg (Bundle.TotalSpace.mk _) (mfderiv_pullback φ J a.1 a.2.1 a.2.2)

/-! ### Homotopies -/

variable {T : ℝ} {J J' : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
  {K : ℝ → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- A path is homotopic to itself by the constant homotopy. -/
theorem isHomotopy_const (hJ : IsAlmostComplexPath I J) (T : ℝ) :
    IsHomotopy T J J fun s _ => J s :=
  ⟨(isAlmostComplexFamily_const_iff J).2 hJ, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- A homotopy can be run backwards. -/
theorem isHomotopy_reverse (h : IsHomotopy T J J' K) : IsHomotopy T J' J fun s t => K s (-t) := by
  refine ⟨⟨fun s hs t => h.1.1 s hs (-t), ?_⟩, fun s hs t =>
    ⟨fun ht => (h.2 s hs _).2 (by linarith), fun ht => (h.2 s hs _).1 (by linarith)⟩⟩
  refine h.1.2.comp (((contDiff_fst.prodMk contDiff_snd.neg).contMDiff.comp
    contMDiff_fst).prodMk contMDiff_snd).contMDiffOn (f := fun a : (ℝ × ℝ) × TangentBundle I X =>
      ((a.1.1, -a.1.2), a.2)) fun a ha => ⟨⟨ha.1.1, trivial⟩, trivial⟩

/-- At every time a homotopy is a path of almost complex structures. -/
theorem isAlmostComplexPath_of_isHomotopy (h : IsHomotopy T J J' K) (t : ℝ) :
    IsAlmostComplexPath I fun s => K s t :=
  ⟨fun s hs => h.1.1 s hs t, h.1.2.comp (((contMDiff_fst.prodMk_space contMDiff_const).prodMk
    contMDiff_snd).contMDiffOn (f := fun a : ℝ × TangentBundle I X => ((a.1, t), a.2)))
      fun _ ha => ⟨⟨ha.1, trivial⟩, trivial⟩⟩

/-- It is enough that the family is constant for `t < -T` and for `t > T`. -/
theorem isHomotopy_iff_lt : IsHomotopy T J J' K ↔ IsAlmostComplexFamily I K ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (t < -T → K s t = J s) ∧ (T < t → K s t = J' s) := by
  refine and_congr_right fun hK => forall₂_congr fun s hs => ?_
  have hc : ∀ (x : X) (v : E), Continuous fun t => (K s t x v : E) := fun x v => by
    have h1 : Continuous fun t => (⟨x, K s t x v⟩ : TangentBundle I X) :=
      hK.2.continuousOn.comp_continuous (f := fun t : ℝ => ((s, t), (⟨x, v⟩ : TangentBundle I X)))
        (by fun_prop) fun t => ⟨⟨hs, trivial⟩, trivial⟩
    exact (FiberBundle.totalSpaceMk_isInducing E (TangentSpace I) x).continuous_iff.2 h1
  have key : ∀ (A : Set ℝ) (L : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x),
      (∀ t ∈ A, K s t = L) → ∀ t ∈ closure A, K s t = L := fun A L h t ht => by
    funext x
    have : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
    ext v
    exact Set.EqOn.closure (fun t ht => congrFun (congrArg DFunLike.coe (congrFun (h t ht) x)) v)
      (hc x v) continuous_const ht
  constructor
  · exact fun h t => ⟨fun ht => (h t).1 ht.le, fun ht => (h t).2 ht.le⟩
  · refine fun h t => ⟨fun ht => key (Iio (-T)) _ (fun t ht => (h t).1 ht) t ?_,
      fun ht => key (Ioi T) _ (fun t ht => (h t).2 ht) t ?_⟩
    · rwa [closure_Iio]
    · rwa [closure_Ioi]

/-! ### Infinitesimal perturbations -/

/-- The velocity at `τ = 0` of a curve `L_τ` of paths of almost complex structures that does not
move on `V`. -/
theorem mem_directions_of_hasDerivAt {V : Set X}
    {K : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
    {L : ℝ → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun a : ℝ × TangentBundle I X => (⟨a.2.1, K a.1 a.2.1 a.2.2⟩ : TangentBundle I X))
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hL : ∀ τ, IsAlmostComplexPath I (L τ))
    (hV : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, L τ s x = L 0 s x)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      HasDerivAt (fun τ => (L τ s x : E →L[ℝ] E)) (K s x : E →L[ℝ] E) 0) :
    K ∈ directions V (L 0) := by
  refine ⟨hK, fun s hs x => ?_⟩
  let j : ℝ → E →L[ℝ] E := fun τ => L τ s x
  let k : E →L[ℝ] E := K s x
  have hj : HasDerivAt j k 0 := hd s hs x
  have hjj : j * j = fun _ => -1 := by
    funext τ
    ext v
    exact (hL τ).1 s hs x v
  have h1 := hj.mul hj
  rw [hjj] at h1
  refine ⟨eq_neg_of_add_eq_zero_right (h1.unique (hasDerivAt_const _ _) : k * j 0 + j 0 * k = 0),
    fun hx => ?_⟩
  have h2 : j = fun _ => j 0 := funext fun τ => hV τ s hs x hx
  rw [h2] at hj
  exact (hj.unique (hasDerivAt_const _ _) : k = 0)

/-- Conversely an infinitesimal perturbation is, at every point, the velocity of a curve of complex
structures of the tangent space. -/
theorem exists_curve_of_mem_directions [CompleteSpace E] {V : Set X}
    {J K : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x} (hJ : IsAlmostComplexPath I J)
    (hK : K ∈ directions V J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : X) :
    ∃ c : ℝ → E →L[ℝ] E, (∀ τ, c τ * c τ = -1) ∧ c 0 = J s x ∧ HasDerivAt c (K s x) 0 := by
  let j : E →L[ℝ] E := J s x
  let k : E →L[ℝ] E := K s x
  have hjj : j * j = -1 := by
    ext v
    exact hJ.1 s hs x v
  have hjk : j * k = -(k * j) := (hK.2 s hs x).1
  let A : E →L[ℝ] E := (2 : ℝ)⁻¹ • (j * k)
  have hA : A * j - j * A = k := by
    simp only [A, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [show j * k * j - j * (j * k) = (2 : ℝ) • k by
      rw [← mul_assoc j j k, hjj, hjk, neg_mul, mul_assoc, hjj, two_smul]
      simp, smul_smul]
    norm_num
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hexp : ∀ (τ : ℝ) (B : E →L[ℝ] E), NormedSpace.exp (τ • -B) * NormedSpace.exp (τ • B) = 1 :=
    fun τ B => by
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl B).neg_left.smul_left τ).smul_right τ)]
      simp
  refine ⟨fun τ => NormedSpace.exp (τ • A) * j * NormedSpace.exp (τ • -A), fun τ => ?_, ?_, ?_⟩
  · calc _ = NormedSpace.exp (τ • A) * j * (NormedSpace.exp (τ • -A) * NormedSpace.exp (τ • A)) *
          j * NormedSpace.exp (τ • -A) := by simp only [mul_assoc]
      _ = -(NormedSpace.exp (τ • A) * NormedSpace.exp (τ • -A)) := by
        rw [hexp, mul_one, mul_assoc _ j j, hjj, mul_neg_one, neg_mul]
      _ = -1 := by simpa using hexp τ (-A)
  · simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    rfl
  · have h1 := hasDerivAt_exp_smul_const A (0 : ℝ)
    have h2 := hasDerivAt_exp_smul_const (-A) (0 : ℝ)
    have h3 := (h1.mul_const j).mul h2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg, hA]
      at h3
    exact h3

end General

/-- On symmetric products the pullback is the path that corresponds to the given one under the map
that `h` induces. -/
theorem intertwinesPaths_pullback {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n : ℕ} {h : S → S'}
    (F : SymmetricProductSpace S n ≃ₘ⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ SymmetricProductSpace S' n)
    (hF : ∀ x, Carries h x (F x))
    (J : ℝ → ∀ x : SymmetricProductSpace S' n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    IntertwinesPaths h (pullback F J) J :=
  ⟨F, hF, fun r _ x v => mfderiv_pullback F J r x v⟩

/-- The official families over the strip are the homotopies through nearly symmetric structures. -/
theorem isStripFamily_univ_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} :
    IsStripFamily a b B V g univ J J' T K ↔
      IsHomotopy T J J' K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, IsNearlySymmetric a b B V g (K s t) := by
  rw [isHomotopy_iff_lt]
  constructor
  · exact fun h => ⟨⟨h.1, fun s hs t => (h.2 s hs t).2⟩, fun s hs t => (h.2 s hs t).1.1⟩
  · exact fun h => ⟨h.1.1, fun s hs t => ⟨⟨h.2 s hs t, trivial⟩, h.1.2 s hs t⟩⟩

/-- On the plane multiplication by `i` is joined to a sheared structure. -/
theorem isHomotopy_shearedJ : IsHomotopy (X := Fin 1 → ℂ) (I := 𝓘(ℝ, Fin 1 → ℂ)) 1
    (fun _ => shearedJ fun _ => 0) (fun _ => shearedJ fun _ => 1)
    fun _ t => shearedJ fun _ => Real.smoothTransition ((t + 1) / 2) := by
  refine ⟨ShearedFamily.isAlmostComplexFamily_shearedJ
    (f := fun q => Real.smoothTransition ((q.1.2 + 1) / 2))
    (Real.smoothTransition.contDiff.comp (by fun_prop)), fun s _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · exact congrArg (fun r => shearedJ fun _ => r)
      (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact congrArg (fun r => shearedJ fun _ => r)
      (Real.smoothTransition.one_of_one_le (by linarith))

/-- Multiplication by `i` is not joined to multiplication by `-i`: on the way the image of `1` would
be real. -/
theorem not_isHomotopy_neg (T : ℝ)
    (K : ℝ → ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p) :
    ¬ IsHomotopy T (fun s => scalarFamily Complex.I s 0) (fun s => scalarFamily (-Complex.I) s 0)
      K := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hc : Continuous fun t => (K 0 t 0 (1 : ℂ) : ℂ).im := by
    have h1 := h.1.2.continuousOn.comp_continuous
      (f := fun t : ℝ => ((0, t), (⟨0, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)))
        (by fun_prop) fun t => ⟨⟨h0, trivial⟩, trivial⟩
    exact Complex.continuous_im.comp
      ((FiberBundle.totalSpaceMk_isInducing ℂ (TangentSpace 𝓘(ℝ, ℂ)) (0 : ℂ)).continuous_iff.2 h1)
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t => (K 0 t 0 (1 : ℂ) : ℂ).im := by
    refine mem_range_of_exists_le_of_exists_ge hc ⟨|T|, ?_⟩ ⟨-|T|, ?_⟩
    · rw [(h.2 0 h0 _).2 (le_abs_self T)]
      change (-Complex.I * 1).im ≤ 0
      simp
    · rw [(h.2 0 h0 _).1 (neg_le_neg (le_abs_self T))]
      change 0 ≤ (Complex.I * 1).im
      simp
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (K 0 t 0 (1 : ℂ) : ℂ) = r • (1 : ℂ) :=
    ⟨(K 0 t 0 (1 : ℂ) : ℂ).re, Complex.ext (by simp) (by simpa using ht)⟩
  have h2 : (r • r • (1 : ℂ) : ℂ) = -1 :=
    ((congrArg (r • ·) hr).symm.trans ((map_smul (K 0 t 0) r (1 : ℂ)).symm.trans
      (congrArg (K 0 t 0) hr.symm))).trans (h.1.1 0 h0 t 0 (1 : ℂ))
  have h3 := congrArg Complex.re h2
  simp at h3
  nlinarith [mul_self_nonneg r]

section Plane

/-- Conjugation is an infinitesimal perturbation of multiplication by `i`. -/
theorem conj_mem_directions : (fun _ _ => (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ∈
    directions (X := ℂ) (I := 𝓘(ℝ, ℂ)) ∅
      fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) := by
  refine ⟨contMDiffOn_field (L := fun _ => (Complex.conjCLE : ℂ →L[ℝ] ℂ)) contDiff_const,
    fun s _ x => ⟨?_, fun h => h.elim⟩⟩
  refine ContinuousLinearMap.ext fun v : ℂ => ?_
  change Complex.I * (starRingEnd ℂ) v = -(starRingEnd ℂ) (Complex.I * v)
  simp

/-- It is none if the structure has to stay the same on all of the plane. -/
theorem conj_notMem_directions : (fun _ _ => (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ∉
    directions (X := ℂ) (I := 𝓘(ℝ, ℂ)) univ
      fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) := fun h => by
  have h1 : (starRingEnd ℂ) 1 = 0 :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) ((h.2 0 (by simp) (0 : ℂ)).2 trivial)
  simp at h1

/-- The structure itself is no infinitesimal perturbation. -/
theorem self_notMem_directions :
    (fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)) ∉
      directions (X := ℂ) (I := 𝓘(ℝ, ℂ)) ∅
        fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) := fun h => by
  have h1 : Complex.I * (Complex.I * 1) = -(Complex.I * (Complex.I * 1)) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (h.2 0 (by simp) (0 : ℂ)).1
  norm_num [← mul_assoc] at h1

/-! ### Pullbacks on the plane -/

/-- Pulling back along conjugation turns multiplication by `i` into multiplication by `-i`. -/
theorem pullback_conj : pullback Complex.conjCLE.toDiffeomorph
    (fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)) =
      fun _ _ => (-Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) := by
  refine ((eq_pullback_iff _ _ _).2 fun s x (v : ℂ) => ?_).symm
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.conjCLE.toDiffeomorph x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := mfderiv_eq_fderiv.trans Complex.conjCLE.fderiv
  rw [h]
  change (starRingEnd ℂ) (-Complex.I * v) = Complex.I * (starRingEnd ℂ) v
  simp

/-- The shear `x + iy ↦ x + y + iy` of the plane. -/
noncomputable def shearMap : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun z := z + z.im
  invFun z := z - z.im
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := (contDiff_id.add
    (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)).contMDiff
  contMDiff_invFun := (contDiff_id.sub
    (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)).contMDiff

/-- Pulling back along the shear gives the structure with the matrix `(-1, -2; 1, 1)`. -/
theorem pullback_shearMap : pullback shearMap (fun s => scalarFamily Complex.I s 0) =
    fun _ _ => shear (-1) := by
  refine ((eq_pullback_iff _ _ _).2 fun s x (v : ℂ) => ?_).symm
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) shearMap x =
      (ContinuousLinearMap.id ℝ ℂ + Complex.ofRealCLM ∘L Complex.imCLM : ℂ →L[ℝ] ℂ) :=
    mfderiv_eq_fderiv.trans
      (ContinuousLinearMap.id ℝ ℂ + Complex.ofRealCLM ∘L Complex.imCLM : ℂ →L[ℝ] ℂ).fderiv
  rw [h]
  change shear (-1) v + ((shear (-1) v).im : ℂ) = Complex.I * (v + (v.im : ℂ))
  apply Complex.ext
  · simp [shear]
    ring
  · simp [shear]

end Plane

end Published2.AlmostComplexPath.Sanity
