/-
A Heegaard pair of the lens space `L(3, 1)` with an exchange of the handlebodies.
-/
import Canon.FloerAnalysis.DiskRegularity.Sanity
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.ConjugateTorus
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Naturality.TorusSphereFree
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FloerAnalysis.TR.Transversality
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible
import Canon.Lemmas.StatementNotions.ChainNaturality.Exchange
import Canon.Lemmas.StatementNotions.LensInvolution.ConjugateClass
import Canon.Lemmas.StatementNotions.LensInvolution.PeriodicDomain
import Canon.Lemmas.StatementNotions.LensInvolution.SlopedDisks
import Canon.StatementNotions.ChainNaturality.Witnesses.LensTurn

/-!
# A conjugation involution of `L(3, 1)`

The lens space `L(3, 1)` has a Heegaard pair of genus one on the torus of two angles.  Its circles
have different slopes, so every holomorphic disk is constant, and its periodic domains are zero.
The exchange of the coordinates of `ℂ²` is isotopic to the identity and carries the pair to its
conjugate.  So the pair has a conjugation involution at every `Spin^c` structure, also at one that
differs from its conjugate.

## Main definitions

* `StatementNotions.LensInvolution.basedTurn`: the rotations about the basepoint.
* `StatementNotions.LensInvolution.diagram`, `StatementNotions.LensInvolution.vertex`: the pair.

## Main results

* `StatementNotions.LensInvolution.isConjugate`: the exchange carries the pair to its conjugate.
* `StatementNotions.LensInvolution.exists_isConjugationInvolution`: the involution.
-/

open scoped Manifold ContDiff Real ENNReal
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.LensDiagram

noncomputable section

namespace StatementNotions.LensInvolution

/-! ### Constant disks -/

/-- Where every disk is constant, the moduli spaces are cut out transversally. -/
theorem isTransverse_of_eq_const {D : PointedDiagram} {A : AnalyticData D} (J : A.PathsOf)
    (hJ : ∀ x y u, TR.IsDisc A J x y u → u = ContinuousMap.const _ x.1) :
    FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  rintro x y φ u ⟨hac, hw, rfl, hol⟩
  obtain rfl := hJ x y u ⟨hw, hol⟩
  obtain rfl : x = y := Subtype.ext (hw.2.1 StripPath.topPoint rfl)
  have hs := DiskRegularitySanity.const_disk (I := 𝓘(ℝ, Fin D.d → ℂ)) x.1
  refine Transverse.exists_transverse_stripRep (p := 4) (by norm_num) (by norm_num) hac hw hol hs.1
    hs.2 ?_ fun h => TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J
  have hconst : Continuation.IsPathJoining (fun _ : ℝ => J.1) J.1 J.1 0 :=
    ⟨fun _ => J.2.1, fun _ _ => rfl, fun _ _ => rfl, fun x₀ =>
      ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 J.2.1).2 x₀).comp
        contDiff_snd.contDiffOn fun _ hb => hb.2⟩
  exact Continuation.isRegularMember_const A.toNearlySymmetricData (by norm_num) (by norm_num)
    hconst (fun _ => J.2) x

/-- A straight circle has a linear equation. -/
theorem range_subset_slopedCircle {γ : Circle → AngleTorus} {u : ℂ}
    (h : IsStraight γ u) {a b : ℤ} (hu : a * u.re + b * u.im = 0) :
    ∃ s, range γ ⊆ slopedCircle a b s := by
  obtain ⟨w, hw⟩ := h
  refine ⟨Circle.exp (a * w.re + b * w.im), ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  rw [hw]
  show Circle.exp _ ^ a * Circle.exp _ ^ b = _
  rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add]
  congr 1
  simp
  linear_combination θ * hu

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {K : EuclideanSpace ℝ (Fin 3) → M} {α β : Fin 1 → Circle → AngleTorus} {u v : ℂ}
  {z : AngleTorus} {a b c d : ℤ}

/-- **The path at the complex structure is generic** on a diagram of two straight circles whose
velocities have integral equations. -/
theorem path_mem_genericPaths (h : IsPlaneCollar o H₁ H₂ K)
    (hα : ∀ i, IsStraight (α i) u) (hβ : ∀ i, IsStraight (β i) v) (hαi : ∀ i, Injective (α i))
    (hβi : ∀ i, Injective (β i)) (huv : u.re * v.im - u.im * v.re ≠ 0)
    (hd : Manifold3.IsHeegaardDiagram 1 H₁ H₂ (fun i => inclusion K ∘ α i)
      fun i => inclusion K ∘ β i) (hz : z ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β)
    (hab : a * u.re + b * u.im = 0) (hcd : c * v.re + d * v.im = 0) (habcd : a * d - b * c ≠ 0) :
    (fun _ => complexStructure (h.straightDiagram hα hβ hαi hβi huv hd hz).SymProduct) ∈
      GenericPaths (h.straightDiagram hα hβ hαi hβi huv hd hz) := by
  set D := h.straightDiagram hα hβ hαi hβi huv hd hz with hD
  obtain ⟨J₀, hJd, hJ₀⟩ := D.exists_isNearlySymmetric
  have hp : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (complexStructurePath D.SymProduct) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hJd.2.2.2.1 _
  have h0 : IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric
      (complexStructure D.SymProduct) := ⟨hJd, hp⟩
  refine ⟨hp, ⟨{F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
      D.metric F}, ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, h0, ?_,
      TorusSpheres.isSphereFree _ _ _ _⟩, fun _ _ => h0⟩, ?_⟩
  · have := NearlySymmetricContractible.contractibleSpace hJd.2.2.2.1 hJd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
    exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hJd, h⟩⟩ :
      {F : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
        IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric F} =
        NearlySymmetricContractible.structures D.nearDiagonal D.metric)).contractibleSpace
  · obtain ⟨s, hs⟩ := range_subset_slopedCircle (hα 0) hab
    obtain ⟨t, ht⟩ := range_subset_slopedCircle (hβ 0) hcd
    exact isTransverse_of_eq_const (A := AnalyticBridge.data D Nat.one_pos) ⟨_, hp⟩
      fun x y u hu => eq_const_of_symmetric habcd hs ht hu.1 hu.2

section Lens

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {X : BasedThreeManifold} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X.carrier}
  (h : IsLensSpaceProjection (𝓡 3) 3 1 f)
  (ho : (Manifold.sphereOrientation 3).Preserves X.orientation (f ∘ coordSphere.symm))

/-! ### The exchange of the coordinates -/

include h ho in
/-- The basepoint of the diagram lies over a point with equal coordinates. -/
theorem exists_inclusion_point : ∃ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
    inclusion (lensCollar f) point = f x ∧
      (x : EuclideanSpace ℂ (Fin 2)) 0 = (x : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨_, inclusion_lensCollar (isPlaneCollar_lensCollar h ho) ⟨π, π⟩, rfl⟩

/-- The rotation of the lens space based at the basepoint of the diagram. -/
def basedTurn (hb : inclusion (lensCollar f) point = X.basepoint) (t : ℝ) :
    BasedDiffeomorphism X X where
  toDiffeomorph := lensTurn h t
  preserves := preserves_lensTurn h ho t
  map_basepoint := by
    obtain ⟨x, hx, hxx⟩ := exists_inclusion_point h ho
    rw [← hb, hx, lensTurn_eq_self h t hxx]

/-- The exchange is isotopic to the identity. -/
theorem isIsotopicToId_basedTurn (hb : inclusion (lensCollar f) point = X.basepoint) :
    (basedTurn h ho hb π).IsIsotopicToId := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.carrier =>
      lensTurn h (q.1 * π) q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : ℝ × X.carrier => (q.1 * π, q.2) :=
      ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    simpa only [Function.comp_def] using (contMDiff_lensTurn h).comp h1
  refine ⟨basedTurn h ho hb 0, fun y => ?_, fun u => basedTurn h ho hb (u * π), hm,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := h.2.1 y
    refine (lensTurn_apply h 0 x).trans (congrArg f (ComplexSphere.ext ?_ ?_))
    · rw [turn_zero]
      simp
      ring
    · rw [turn_one]
      simp
      ring
  · show lensTurn h (0 * π) x = lensTurn h 0 x
    rw [zero_mul]
  · show lensTurn h (1 * π) x = lensTurn h π x
    rw [one_mul]

/-- The exchange carries the handlebodies to one another. -/
theorem lensTurn_image : lensTurn h π '' lowerBody f = upperBody f ∧
    lensTurn h π '' upperBody f = lowerBody f := by
  constructor <;> ext y <;> constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [lensTurn_pi]
    exact ⟨_, by simpa using hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f (ComplexSphere.swap x), ⟨_, by simpa using hx, rfl⟩, by
      rw [lensTurn_pi]; congr 1; exact ComplexSphere.ext (by simp) (by simp)⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [lensTurn_pi]
    exact ⟨_, by simpa using hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f (ComplexSphere.swap x), ⟨_, by simpa using hx, rfl⟩, by
      rw [lensTurn_pi]; congr 1; exact ComplexSphere.ext (by simp) (by simp)⟩

include ho in
/-- On the Heegaard torus the exchange is that of the angles. -/
theorem lensTurn_inclusion (p : AngleTorus) : lensTurn h π (inclusion (lensCollar f) p) =
    inclusion (lensCollar f) (ConjugateTorus.swapHomeomorph p) := by
  have hK := isPlaneCollar_lensCollar h ho
  obtain ⟨u, v⟩ := p
  obtain ⟨a, rfl⟩ := Circle.exp_surjective u
  obtain ⟨b, rfl⟩ := Circle.exp_surjective v
  refine (congrArg _ (inclusion_lensCollar hK ⟨a, b⟩)).trans
    (Eq.trans ?_ (inclusion_lensCollar hK ⟨b, a⟩).symm)
  rw [lensTurn_pi]
  exact congrArg f (ComplexSphere.ext (by simp [LensTorus.sphereTorusPoint])
    (by simp [LensTorus.sphereTorusPoint]))

/-! ### The Heegaard pair -/

/-- The diagram. -/
def diagram : AnalyticDiagram X.orientation :=
  (isPlaneCollar_lensCollar h ho).straightDiagram isStraight_curveA isStraight_curveB
    injective_curveA injective_curveB (by norm_num) (isHeegaardDiagram_lens h ho) point_notMem

include h ho in
/-- Every periodic domain of the diagram is zero. -/
theorem periodicDomain_eq_zero {φ : X.carrier → ℤ}
    (hφ : IsPeriodicDomain (lowerBody f ∩ upperBody f)
      (circleSet fun i => inclusion (lensCollar f) ∘ curveA i)
      (circleSet fun i => inclusion (lensCollar f) ∘ curveB i) {inclusion (lensCollar f) point} φ)
    {y : X.carrier} (hy : y ∈ (lowerBody f ∩ upperBody f) \
      (circleSet (fun i => inclusion (lensCollar f) ∘ curveA i) ∪
        circleSet fun i => inclusion (lensCollar f) ∘ curveB i)) : φ y = 0 := by
  have hS := (isPlaneCollar_lensCollar h ho).isSurfaceComplexStructure
  rw [← hS.range_eq, ← image_univ, ← image_singleton, circleSet_comp, circleSet_comp] at hφ
  rw [← hS.range_eq, circleSet_comp, circleSet_comp] at hy
  obtain ⟨⟨q, rfl⟩, hq⟩ := hy
  exact eq_zero_of_isPeriodicDomain (hφ.comp hS.isEmbedding) fun hq' =>
    hq (hq'.imp (mem_image_of_mem _) (mem_image_of_mem _))

/-- The pair at a `Spin^c` structure. -/
def vertex (hb : inclusion (lensCollar f) point = X.basepoint) (g : Flavour) (s : X.SpinClass) :
    FloerVertex X g s where
  diagram := diagram h ho
  path _ := complexStructure (diagram h ho).SymProduct
  inclusion_basepoint := hb
  isAdmissible := InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
    (fun _ hφ _ hy => periodicDomain_eq_zero h ho hφ hy) g
  mem_generic := path_mem_genericPaths (a := 1) (b := -2) (c := -2) (d := 1) _ _ _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num)

/-- The exchange carries the pair to its conjugate. -/
theorem isConjugate (hb : inclusion (lensCollar f) point = X.basepoint) (g : Flavour)
    (s s' t : X.SpinClass) (hs : (basedTurn h ho hb π).PushesForward s' t) :
    (vertex h ho hb g s).IsConjugate ((vertex h ho hb g s').push (basedTurn h ho hb π) hs)
      ConjugateTorus.swapHomeomorph := by
  have e : ∀ p : AngleTorus, lensTurn h π (inclusion (lensCollar f)
      (ConjugateTorus.swapHomeomorph p)) = inclusion (lensCollar f) p := fun p =>
    (lensTurn_inclusion h ho _).trans (congrArg _ (Prod.ext rfl rfl))
  have hc : ∀ c c' : Circle → AngleTorus, (∀ z, ConjugateTorus.swapHomeomorph (c' z) = c z) →
      range (lensTurn h π ∘ inclusion (lensCollar f) ∘ c) = range (inclusion (lensCollar f) ∘ c') :=
    fun c c' hcc => congrArg range (funext fun z => by
      rw [comp_apply, comp_apply, ← hcc, e]; rfl)
  exact ⟨⟨rfl, (lensTurn_image h).1, (lensTurn_image h).2, funext e,
    ⟨ConjugateTorus.contMDiff_swap, ConjugateTorus.mfderiv_swap_mul_I⟩,
    congrArg range (funext fun i => hc _ _ fun _ => rfl),
    congrArg range (funext fun i => hc _ _ fun _ => rfl), rfl⟩, ConjugateTorus.intertwinesPaths_neg⟩

end Lens

/-- **The lens space `L(3, 1)` has a conjugation involution between two different structures.**  At
the first of them the pair also has a conjugate pair with a naturality map back, to which there is
no map `η`. -/
theorem exists_isConjugationInvolution (g : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X g s)
      (m : FloerVertex X g (SmoothEulerStructure.conj s)) (ι : n.Chains →ₗ[ZMod 2] m.Chains)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (Φ : n'.Chains →ₗ[ZMod 2] n.Chains),
      SmoothEulerStructure.conj s ≠ s ∧ IsConjugationInvolution n m ι ∧ n.IsConjugate n' h ∧
        IsNaturalityMap n' n Φ ∧ n.conjugationIso n' h = 0 := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth 3 three_pos 1
    isCoprime_one_right
  have h : IsLensSpaceProjection (𝓡 3) 3 1 (LensSpace.mk 3 1) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, ho⟩ := h.exists_orientation
  have := h.compactSpace
  have := h.connectedSpace
  have := h.t2Space three_pos
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) (LensSpace 3 1)
  obtain ⟨s, hs⟩ := exists_conj_ne h le_rfl
  let X : BasedThreeManifold :=
    { carrier := LensSpace 3 1, orientation := o,
      basepoint := inclusion (lensCollar (LensSpace.mk 3 1)) point }
  have hi := isIsotopicToId_basedTurn (X := X) h ho rfl
  have hp := FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId hi
  have hc := isConjugate (X := X) h ho rfl g s s s (hp s)
  exact ⟨X, s, vertex (X := X) h ho rfl g s, _, vertex (X := X) h ho rfl g _, _, _, _, hs,
    ChainNaturality.isConjugationInvolution_of_exchange rfl rfl hi
      (isConjugate (X := X) h ho rfl g s _ _ (hp _)), hc,
    ChainNaturality.isNaturalityMap_pushChains_symm _ hi, if_neg fun h₀ => hs h₀.2⟩

end StatementNotions.LensInvolution

end
