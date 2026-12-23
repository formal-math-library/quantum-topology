import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ClosureLoops
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ClosureTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscResolution
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.PlanarValue

/-!
# The bracket of a closure

The bracket in space of the closure of the part of a link over a disc satisfies the crossing
relation over the disc, is kept by isotopies over a smaller disc, and on a part without crossings
is given by the loops and the half turns.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

open Skein SpaceBracket

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M}

/-- A positive embedding whose range lies in that of another one is positive in the coordinates
of that one. -/
lemma Skein.IsPositiveEmbedding.invFun_comp {φ ψ : E3 → M} (hφ : IsPositiveEmbedding o φ)
    (hψ : IsPositiveEmbedding o ψ) (h : range ψ ⊆ range φ) :
    IsPositiveEmbedding (standardOrientation 3) (invFun φ ∘ ψ) := by
  have hleft := leftInverse_invFun hφ.1.injective
  have hback : φ ∘ (invFun φ ∘ ψ) = ψ := funext fun q => invFun_eq (h ⟨q, rfl⟩)
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (invFun φ ∘ ψ) := fun q => by
    obtain ⟨x, hx⟩ := h ⟨q, rfl⟩
    exact (hx ▸ contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv x)).comp q (hψ.2.1 q)
  refine ⟨IsOpenEmbedding.of_comp _ hφ.1 (hback.symm ▸ hψ.1), hsm,
    finrank_euclideanSpace_fin, fun q => ?_⟩
  obtain ⟨hE, hpos⟩ := hψ.2.2
  refine ((hφ.preservesOrientation_differential (invFun φ (ψ q))).2 _).2 ?_
  convert hpos q using 2
  · exact congrFun hback q
  · simp only [frameMap]
    have hd := mfderiv_comp q (hφ.2.1.mdifferentiable (by simp) _) (hsm.mdifferentiable (by simp) q)
    rw [hback] at hd
    exact (DFunLike.congr_fun hd _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [T2Space M]
  {p : M → F}

namespace FibreWindow

variable (W : FibreWindow I o p) (r : ℝ) (v : ℝ × ℝ)

/-- The framed points of the closure of the part of `T` over the disc by the inverted part
of `S`. -/
def closureSupport (T S : FramedLink J M) : Set (TangentBundle (𝓡 3) E3) :=
  W.discPart T ∪ outerPoint r v '' W.discPart S

variable {R : Type*} [CommRing R]

open Classical in
/-- The bracket of a closure, and zero if there is none. -/
def closureValue (A : Rˣ) (S T : FramedLink J M) : R :=
  if h : ∃ C : FramedLink (𝓡 3) E3, C.support = W.closureSupport r v T S then
    linkValue A h.choose else 0

variable {W r v} {c : ℝ} {Θ : Set (ℝ × ℝ)} {A : Rˣ} {L₀ S T T' : FramedLink J M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Every closure has the bracket of the closure. -/
lemma closureValue_eq {C : FramedLink (𝓡 3) E3}
    (hC : C.support = W.closureSupport r v T S) : W.closureValue r v A S T = linkValue A C := by
  have h : ∃ C : FramedLink (𝓡 3) E3, C.support = W.closureSupport r v T S := ⟨C, hC⟩
  rw [closureValue, dif_pos h]
  exact linkValue_eq_of_isIsotopic A
    (FramedLink.isIsotopic_of_support_eq (h.choose_spec.trans hC.symm))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Spokes are kept by changes inside a smaller cylinder. -/
theorem HasSpokes.of_agreesOutside (h : W.HasSpokes c Θ T) (ha : W.AgreesOutside r T T')
    (hr : r ^ 2 ≤ Real.exp (-(2 * c))) : W.HasSpokes c Θ T' := by
  refine ⟨h.pos, h.unit, fun z hz => Iff.trans ?_ (h.mem_iff z hz)⟩
  have hn : (tangentMap (𝓡 3) J W.space z).proj ∉ W.tube r := by
    rintro ⟨q, hq, e⟩
    rw [W.isPositiveEmbedding.1.injective e] at hq
    exact absurd (hz.1.trans_le hq) (not_lt.2 hr)
  exact ⟨fun hm => (ha.symm.subset ⟨hm, hn⟩).1, fun hm => (ha.subset ⟨hm, hn⟩).1⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Parts with common spokes have a closure. -/
theorem exists_closure (hp : ContMDiff J I ∞ p) (hv : IsAxisShift r v)
    (him : ∀ i t, T.shadowVelocity I p i t ≠ 0) (himS : ∀ i t, S.shadowVelocity I p i t ≠ 0)
    (hT : W.HasSpokes c Θ T) (hS : W.HasSpokes c Θ S) (hpole : AvoidsPole r v (W.discPart S)) :
    ∃ C : FramedLink (𝓡 3) E3, C.support = W.closureSupport r v T S := by
  obtain ⟨α, β, _, _, P, len, θ, hP, -⟩ := hT.exists_isSpokedFamily hp him
  obtain ⟨α', β', _, _, Q, len', θ', hQ, -⟩ := hS.exists_isSpokedFamily hp himS
  obtain ⟨m, hG, hU⟩ := exists_isGluable_closurePath hT.unit hP hQ hv hpole
  obtain ⟨C, hC⟩ := hG.exists_framedLink
  exact ⟨C, hC.trans hU⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The outer half of a closure lies outside the open cylinder. -/
lemma one_le_axisDistSq_of_mem_outer (hv : IsAxisShift r v)
    (hpole : AvoidsPole r v (W.discPart S)) :
    ∀ z ∈ outerPoint r v '' W.discPart S, 1 ≤ axisDistSq z.proj := by
  rintro _ ⟨z, hz, rfl⟩
  rcases hz.2.eq_or_lt with h | h
  · exact (axisDistSq_outerMap_eq_one hv.ne_zero hv.sq_lt_one h).ge
  · exact (one_lt_axisDistSq_outerMap hv.ne_zero hv.sq_lt_one hv.injective h (hpole z hz)).le

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The bracket of closures has the crossing relation over the smaller disc. -/
theorem closureValue_crossing (hp : ContMDiff J I ∞ p) (hv : IsAxisShift r v)
    (himS : ∀ i t, S.shadowVelocity I p i t ≠ 0) (hS : W.HasSpokes c Θ S)
    (hpole : AvoidsPole r v (W.discPart S)) {TA TB : FramedLink J M}
    (him : ∀ i t, T.shadowVelocity I p i t ≠ 0) (himA : ∀ i t, TA.shadowVelocity I p i t ≠ 0)
    (himB : ∀ i t, TB.shadowVelocity I p i t ≠ 0) (hT : W.HasSpokes c Θ T)
    (hTA : W.HasSpokes c Θ TA) (hTB : W.HasSpokes c Θ TB)
    {W' : FibreWindow I o p} {K : Set (TangentBundle J M)} (hN : range W'.base ⊆ W.openDisc r)
    (hX : AgreesWith W'.space K crossingModel T) (hA : AgreesWith W'.space K smoothingModelA TA)
    (hB : AgreesWith W'.space K smoothingModelB TB) :
    W.closureValue r v A S T = (A : R) * W.closureValue r v A S TA +
      (↑A⁻¹ : R) * W.closureValue r v A S TB := by
  have hφ := W.isPositiveEmbedding
  have hψ := W'.isPositiveEmbedding
  have htube : ∀ q, W'.space q ∈ W.openTube r := fun q => mem_openTube_of_mem_openDisc
    (hN ⟨planeProj q, (W'.proj_space q).symm⟩)
  have hsub : range W'.space ⊆ range W.space := by
    rintro _ ⟨q, rfl⟩
    exact image_subset_range _ _ (htube q)
  have hsmall : ∀ q, axisDistSq (invFun W.space (W'.space q)) < 1 := fun q => by
    obtain ⟨x, hx, e⟩ := htube q
    rw [← e, leftInverse_invFun hφ.1.injective x]
    exact lt_trans hx hv.sq_lt_one
  set φ' := invFun W.space ∘ W'.space
  have hφ' : IsPositiveEmbedding (standardOrientation 3) φ' := hφ.invFun_comp hψ hsub
  set K' : Set (TangentBundle (𝓡 3) E3) :=
    {z | tangentMap (𝓡 3) J W.space z ∈ K ∧ axisDistSq z.proj ≤ 1} ∪
      outerPoint r v '' W.discPart S
  have hlift : ∀ z : TangentBundle (𝓡 3) E3, tangentMap (𝓡 3) (𝓡 3) φ' z =
      tangentMap J (𝓡 3) (invFun W.space) (tangentMap (𝓡 3) J W'.space z) := fun z => by
    refine tangentMap_comp_at _ ?_ (hψ.2.1.mdifferentiable (by simp) _)
    obtain ⟨x, hx⟩ := hsub ⟨z.proj, rfl⟩
    exact hx ▸ (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv x)).mdifferentiableAt
      (by simp)
  have hagree : ∀ {Z : Set E3} {X : FramedLink J M} {C : FramedLink (𝓡 3) E3},
      AgreesWith W'.space K Z X → C.support = W.closureSupport r v X S →
      AgreesWith φ' K' Z C := by
    intro Z X C hX hC
    refine ⟨disjoint_left.2 ?_, hC.trans (Subset.antisymm ?_ ?_)⟩
    · rintro _ ⟨z, hz | hz, rfl⟩ ⟨q, hq, e⟩
      · refine disjoint_left.1 hX.1 (mem_image_of_mem _ hz.1) ⟨q, hq, ?_⟩
        show W'.space q = W.space z.proj
        rw [← e]
        exact (invFun_eq (hsub ⟨q, rfl⟩)).symm
      · have h1 := one_le_axisDistSq_of_mem_outer hv hpole z hz
        rw [← e] at h1
        exact absurd h1 (not_le.2 (hsmall q))
    · rintro z (⟨hz, hz1⟩ | hz)
      · rcases hX.2.subset hz with hk | ⟨q, hq, hqz⟩
        · exact .inl (.inl ⟨hk, hz1⟩)
        · refine .inr ⟨q, hq, ?_⟩
          exact ((hlift _).trans (congrArg (tangentMap J (𝓡 3) (invFun W.space)) hqz)).trans
            (tangentMap_invFun_left hφ.2.1 hφ.1 hφ.bijective_mfderiv z)
      · exact .inl (.inr hz)
    · rintro z ((⟨hk, hz1⟩ | hz) | ⟨q, hq, rfl⟩)
      · exact .inl ⟨hX.2.symm.subset (.inl hk), hz1⟩
      · exact .inr hz
      · refine .inl ⟨?_, (hsmall q).le⟩
        refine (congrArg (· ∈ X.support) ?_).mpr (hX.2.symm.subset (.inr ⟨q, hq, rfl⟩))
        exact (congrArg (tangentMap (𝓡 3) J W.space) (hlift _)).trans
          (tangentMap_invFun_right hφ.2.1 hφ.1 hφ.bijective_mfderiv (hsub ⟨q, rfl⟩))
  obtain ⟨C, hC⟩ := exists_closure hp hv him himS hT hS hpole
  obtain ⟨CA, hCA⟩ := exists_closure hp hv himA himS hTA hS hpole
  obtain ⟨CB, hCB⟩ := exists_closure hp hv himB himS hTB hS hpole
  rw [closureValue_eq hC, closureValue_eq hCA, closureValue_eq hCB]
  exact linkValue_of_kauffmanTriple A
    ⟨φ', K', hφ', hagree hX hC, hagree hA hCA, hagree hB hCB⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The bracket of closures is kept by isotopies that move points over the smaller disc only. -/
theorem closureValue_eq_of_family (hp : ContMDiff J I ∞ p) (hv : IsAxisShift r v)
    (himS : ∀ i t, S.shadowVelocity I p i t ≠ 0) (hS : W.HasSpokes c Θ S)
    (hpole : AvoidsPole r v (W.discPart S)) (him : ∀ i t, T.shadowVelocity I p i t ≠ 0)
    (hT : W.HasSpokes c Θ T) {Φ : Fin T.numComponents → ℝ × ℝ → TangentBundle J M}
    (hΦ : FramedLink.IsSmoothFamily Φ) (h0 : ∀ i t, Φ i (0, t) = T.band i t)
    (hstay : ∀ i t, (∀ a, Φ i (a, t) = T.band i t) ∨ ∀ a, (Φ i (a, t)).proj ∈ W.tube r)
    (hT' : T'.support = (hΦ.member 1).support) :
    W.closureValue r v A S T' = W.closureValue r v A S T := by
  have hφ := W.isPositiveEmbedding
  obtain ⟨C, hC⟩ := exists_closure hp hv him himS hT hS hpole
  have hout := one_le_axisDistSq_of_mem_outer hv hpole
  set U : Set E3 := {q | axisDistSq q < 1}
  have hKU : W.tube r ⊆ W.space '' U := image_mono fun q (hq : axisDistSq q ≤ r ^ 2) =>
    show axisDistSq q < 1 by linarith [hv.sq_lt_one]
  have hCL : tangentMap (𝓡 3) J W.space '' (C.support ∩ TotalSpace.proj ⁻¹' U) =
      T.support ∩ TotalSpace.proj ⁻¹' (W.space '' U) := by
    rw [hC]
    refine Subset.antisymm ?_ fun z ⟨hz, q, hq, hqz⟩ => ?_
    · rintro _ ⟨z, ⟨hz | hz, hzU⟩, rfl⟩
      · exact ⟨hz.1, mem_image_of_mem _ hzU⟩
      · exact absurd hzU (not_lt.2 (hout z hz))
    · have hback : tangentMap (𝓡 3) J W.space (tangentMap J (𝓡 3) (invFun W.space) z) = z :=
        tangentMap_invFun_right hφ.2.1 hφ.1 hφ.bijective_mfderiv ⟨q, hqz⟩
      have hproj : (tangentMap J (𝓡 3) (invFun W.space) z).proj = q := by
        show invFun W.space z.proj = q
        rw [← hqz, leftInverse_invFun hφ.1.injective q]
      exact ⟨_, ⟨.inl ⟨hback.symm ▸ hz, hproj.symm ▸ hq.le⟩, by rw [mem_preimage, hproj]; exact hq⟩,
        hback⟩
  obtain ⟨C', hiso, hC'in, hC'out⟩ := FramedLink.exists_transferred_isotopy hφ.2.1 hφ.1
    hφ.bijective_mfderiv (isOpen_lt contDiff_axisDistSq.continuous continuous_const)
    (W.isClosed_tube hp.continuous r) hKU hCL hΦ h0 hstay
  -- on the cylinder nothing moves
  have hrest : ∀ {z : TangentBundle J M}, z.proj ∉ W.tube r → (z ∈ T'.support ↔ z ∈ T.support) := by
    intro z hz
    rw [hT']
    constructor
    · intro h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      rcases hstay i t with h | h
      · exact mem_iUnion.2 ⟨i, t, (h 1).symm⟩
      · exact absurd (h 1) hz
    · intro h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      rcases hstay i t with h | h
      · exact mem_iUnion.2 ⟨i, t, h 1⟩
      · exact absurd (h0 i t ▸ h 0) hz
  have hnt : ∀ {z : TangentBundle (𝓡 3) E3}, axisDistSq z.proj = 1 →
      (tangentMap (𝓡 3) J W.space z).proj ∉ W.tube r := by
    rintro z hz ⟨q, hq, e⟩
    rw [hφ.1.injective e] at hq
    exact absurd (hz.symm.le.trans hq) (not_le.2 hv.sq_lt_one)
  have hC' : C'.support = W.closureSupport r v T' S := by
    ext z
    by_cases hzU : z.proj ∈ U
    · have hinj : Injective (tangentMap (𝓡 3) J W.space) :=
        LeftInverse.injective (tangentMap_invFun_left hφ.2.1 hφ.1 hφ.bijective_mfderiv)
      refine ⟨fun h => .inl ⟨hT'.symm.subset (hC'in.subset ⟨z, ⟨h, hzU⟩, rfl⟩).1, le_of_lt hzU⟩,
        ?_⟩
      rintro (⟨h, -⟩ | h)
      · obtain ⟨x, hx, e⟩ := hC'in.symm.subset
          (⟨hT'.subset h, mem_image_of_mem _ hzU⟩ :
            tangentMap (𝓡 3) J W.space z ∈ _ ∩ TotalSpace.proj ⁻¹' (W.space '' U))
        exact hinj e ▸ hx.1
      · exact absurd hzU (not_lt.2 (hout z h))
    · have hiff : z ∈ C'.support ↔ z ∈ C.support :=
        ⟨fun h => (hC'out.subset ⟨h, hzU⟩).1, fun h => (hC'out.symm.subset ⟨h, hzU⟩).1⟩
      rw [hiff, hC]
      refine or_congr_left ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨(hrest (hnt (le_antisymm h.2 (not_lt.1 hzU)))).2 h.1, h.2⟩
      · exact ⟨(hrest (hnt (le_antisymm h.2 (not_lt.1 hzU)))).1 h.1, h.2⟩
  rw [closureValue_eq hC', closureValue_eq hC]
  exact (linkValue_eq_of_isIsotopic A hiso).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The two feet of an arc of a spoked family are partners on the rim. -/
theorem IsSpokedFamily.rimPartner_eq (hp : Continuous p) (hT : W.HasSpokes c Θ T) {α β : Type}
    {P : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3} {len : α ⊕ β → ℝ} {θ : α × Bool → ℝ × ℝ}
    (hP : IsSpokedFamily (W.discPart T) Θ P len θ) (a : α) (b : Bool) :
    W.rimPartner T (W.space (spokePoint (θ (a, b)) 0).proj) =
      W.space (spokePoint (θ (a, !b)) 0).proj := by
  have hmem : ∀ b, W.space (spokePoint (θ (a, b)) 0).proj ∈ W.rim T := fun b =>
    hT.rim_eq.symm.subset ⟨_, hP.ends.subset (mem_range_self _), rfl⟩
  have hsub : W.space '' IsSpokedFamily.pathPoints P len (.inl a) ⊆ T.image ∩ W.tube 1 := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hP.mem (.inl a) ht
    exact ⟨⟨_, h1, rfl⟩, _, by simpa using h2, rfl⟩
  have hj : W.IsJoined T (W.space (spokePoint (θ (a, b)) 0).proj)
      (W.space (spokePoint (θ (a, !b)) 0).proj) :=
    ((hP.isPreconnected_pathPoints _).image _
      W.isPositiveEmbedding.1.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (hP.foot_mem_pathPoints (a, b))) hsub
      (mem_image_of_mem _ (hP.foot_mem_pathPoints (a, !b)))
  have hne : W.space (spokePoint (θ (a, !b)) 0).proj ≠ W.space (spokePoint (θ (a, b)) 0).proj :=
    fun e => by simpa using hP.ends_injective (W.space_spokePoint_injective e)
  have hcase := ((W.rimPartner_spec hp hT.isTransverseToRim (hmem b)).2.2 _ (hmem (!b))).1 hj
  exact (hcase.resolve_left hne).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The bracket of a closure of two parts without crossings. -/
theorem closureValue_simple (hp : IsLineFibred I J p) (w : TurnForms (standardOrientation 3))
    (hv : IsAxisShift r v) (himS : ∀ i t, S.shadowVelocity I p i t ≠ 0)
    (hS : W.HasSpokes c Θ S) (hpole : AvoidsPole r v (W.discPart S))
    (him : ∀ i t, T.shadowVelocity I p i t ≠ 0) (hT : W.HasSpokes c Θ T)
    (hTs : W.IsSimpleOverDisc T) (hSs : W.IsSimpleOverDisc S) {P Q : Θ → Θ}
    (hP : ∀ x : Θ, W.rimPartner T (W.space (spokePoint x.1 0).proj) =
      W.space (spokePoint (P x).1 0).proj)
    (hQ : ∀ x : Θ, W.rimPartner S (W.space (spokePoint x.1 0).proj) =
      W.space (spokePoint (Q x).1 0).proj) :
    ∃ C : FramedLink (𝓡 3) E3, C.support = W.closureSupport r v T S ∧
      Even (halfTurns 𝓘(ℝ, ℝ × ℝ) w planeProj C) ∧
      W.closureValue r v A S T = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^
          (W.discCircles T + W.discCircles S + Gluing.loops P Q) *
        ↑((-(A ^ 3)) ^ (halfTurns 𝓘(ℝ, ℝ × ℝ) w planeProj C / 2) : Rˣ) := by
  obtain ⟨α, β, _, _, PT, len, θ, hPT, hβ⟩ := hT.exists_isSpokedFamily hp.contMDiff him
  obtain ⟨α', β', _, _, QS, len', θ', hQS, hβ'⟩ := hS.exists_isSpokedFamily hp.contMDiff himS
  obtain ⟨C, hC⟩ := exists_closure hp.contMDiff hv him himS hT hS hpole
  have hinjOn : ∀ {X : FramedLink J M}, W.IsSimpleOverDisc X →
      InjOn planeProj (TotalSpace.proj '' W.discPart X) := by
    rintro X hX _ ⟨z, ⟨hz, hz1⟩, rfl⟩ _ ⟨z', ⟨hz', hz1'⟩, rfl⟩ h
    refine W.isPositiveEmbedding.1.injective (hX ⟨⟨_, hz, rfl⟩, _, by simpa using hz1, rfl⟩
      ⟨⟨_, hz', rfl⟩, _, by simpa using hz1', rfl⟩ ?_)
    show p (W.space z.proj) = p (W.space z'.proj)
    rw [W.proj_space, W.proj_space, h]
  have hinj := injOn_planeProj_closure hT.unit hPT hQS hv hpole (hinjOn hTs) (hinjOn hSs)
  obtain ⟨himC, -⟩ := closurePath_immersed_and_halfTurns hT.unit hPT hQS hv hpole hC
  have hmem : ∀ i t, C.curve i t ∈ TotalSpace.proj '' (W.discPart T ∪ outerPoint r v ''
      W.discPart S) := fun i t => ⟨_, hC.subset (mem_iUnion.2 ⟨i, t, rfl⟩), rfl⟩
  have hreg : C.IsRegularShadow 𝓘(ℝ, ℝ × ℝ) planeProj := by
    refine ⟨fun i t => BoundarylessManifold.isInteriorPoint, himC,
      fun i j s t e hne => absurd (hinj (hmem i s) (hmem j t) e) hne,
      fun y hy z hz _ _ e _ => .inl ?_⟩
    obtain ⟨i, s, rfl⟩ := FramedLink.mem_image_iff.1 hy
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image_iff.1 hz
    exact hinj (hmem i s) (hmem j t) e
  have hcross : C.shadowCrossings planeProj = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨y, hy, z, hz, hne, rfl, e⟩
    obtain ⟨i, s, rfl⟩ := FramedLink.mem_image_iff.1 hy
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image_iff.1 hz
    exact hne (hinj (hmem i s) (hmem j t) e.symm)
  obtain ⟨heven, hval⟩ := linkValue_of_shadowCrossings_eq_empty A w hreg hcross
  have hpair : ∀ {X : FramedLink J M} {α β : Type} {RX : α ⊕ β → ℝ → TangentBundle (𝓡 3) E3}
      {l : α ⊕ β → ℝ} {ψ : α × Bool → ℝ × ℝ} {G : Θ → Θ},
      W.HasSpokes c Θ X → IsSpokedFamily (W.discPart X) Θ RX l ψ →
      (∀ x : Θ, W.rimPartner X (W.space (spokePoint x.1 0).proj) =
        W.space (spokePoint (G x).1 0).proj) →
      ∀ x : Θ, ∀ a b, ψ (a, b) = x → ψ (a, !b) = G x := by
    intro X α β RX l ψ G hX hR hG x a b hx
    refine W.space_spokePoint_injective ?_
    show W.space (spokePoint (ψ (a, !b)) 0).proj = W.space (spokePoint (G x).1 0).proj
    rw [← hR.rimPartner_eq hp.contMDiff.continuous hX a b, hx]
    exact hG x
  refine ⟨C, hC, heven, ?_⟩
  rw [closureValue_eq hC, hval,
    numComponents_closure hT.unit hPT hQS hv hpole (hpair hT hPT hP) (hpair hS hQS hQ) hC, hβ, hβ']

end FibreWindow

end Canon

end
