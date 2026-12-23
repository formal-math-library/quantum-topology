import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior

/-!
# Skeins of the torus put next to the core

On the complement of the core of a positively embedded solid torus, a link is pushed radially away
from the core and a skein of the thickened torus is put inside, linearly in both. The push is
joined to the identity by radial moves, so on a link with a meridian nearer to the core than
itself the operator of the meridian gives the link with that meridian added.

## Main results

* `Canon.SolidTorus.coreUnion`
* `Canon.SolidTorus.coreUnion_mk`
* `Canon.SolidTorus.coreMeridianAction`
* `Canon.SolidTorus.coreMeridianAction_mk`
-/

noncomputable section

open Set Function
open Canon.Skein (thickeningOrientation)
open Canon.Skein.Torus (push)
open Canon.KnotPolynomial (meridianFlat)
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}

/-- The profiles from the identity to the push. -/
abbrev moveProfile (s r : ℝ) : ℝ := blendProfile id push (s, r)

/-- Each profile of the move is one. -/
lemma isRadialProfile_moveProfile (s : ℝ) : IsRadialProfile 0 (moveProfile s) :=
  isRadialProfile_id.blend (isRadialProfile_push.mono le_rfl (by norm_num)) s

/-- The moves fix the distances from `13 / 5` on. -/
lemma moveProfile_of_le (s : ℝ) {r : ℝ} (hr : 13 / 5 ≤ r) : moveProfile s r = r := by
  simp [moveProfile, blendProfile, Skein.Torus.push_of_le hr]
  ring

open Classical in
/-- The radial moves from the identity to the push off a thin tube. -/
def radialMove (τ : Circle × ℂ → M) (s : ℝ) (x : M) : M :=
  if x ∈ range τ then τ (radialShift (moveProfile s) (invFun τ x)) else x

omit [TopologicalSpace M] [T2Space M] in
/-- The moves in the coordinates of the tube. -/
lemma radialMove_apply (hi : Injective τ) (s : ℝ) (p : Circle × ℂ) :
    radialMove τ s (τ p) = τ (radialShift (moveProfile s) p) := by
  rw [radialMove, if_pos (mem_range_self p), leftInverse_invFun hi p]

omit [TopologicalSpace M] [T2Space M] in
/-- The move at time `0` is the identity. -/
lemma radialMove_zero (x : M) : radialMove τ 0 x = x := by
  by_cases hx : x ∈ range τ
  · rw [radialMove, if_pos hx, radialShift_eq_self (by simp [moveProfile, blendProfile]),
      invFun_eq hx]
  · rw [radialMove, if_neg hx]

variable (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- A moved point is off the tube and fixed, or moves along its radius. -/
lemma radialMove_cases (s : ℝ) {x : M} (hx : x ∈ coreComplement τ) :
    (x ∉ range τ ∧ radialMove τ s x = x) ∨
      ∃ p : Circle × ℂ, p.2 ≠ 0 ∧ τ p = x ∧
        radialMove τ s x = τ (radialShift (moveProfile s) p) := by
  by_cases hxr : x ∈ range τ
  · obtain ⟨p, rfl⟩ := hxr
    exact .inr ⟨p, fun h => (mem_coreComplement hτ.continuous).1 hx ⟨p.1, by rw [← h]⟩, rfl,
      radialMove_apply hi s p⟩
  · exact .inl ⟨hxr, by rw [radialMove, if_neg hxr]⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- The moves keep off the core. -/
lemma radialMove_mem (s : ℝ) {x : M} (hx : x ∈ coreComplement τ) :
    radialMove τ s x ∈ coreComplement τ := by
  rcases radialMove_cases hτ hi s hx with ⟨-, e⟩ | ⟨p, hp, -, e⟩ <;> rw [e]
  · exact hx
  · exact apply_mem_coreComplement hτ.continuous hi
      (radialShift_snd_ne_zero (isRadialProfile_moveProfile s) hp)

/-- The moves as maps of the complement of the core. -/
def coreMove (s : ℝ) (x : coreComplement τ) : coreComplement τ :=
  ⟨radialMove τ s x, radialMove_mem hτ hi s x.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The moves are injective off the core. -/
lemma coreMove_injective (s : ℝ) : Injective (coreMove hτ hi s) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ e
  refine Subtype.ext ?_
  replace e : radialMove τ s x = radialMove τ s y := congrArg Subtype.val e
  rcases radialMove_cases hτ hi s hx with ⟨hx', ex⟩ | ⟨p, hp, rfl, ex⟩ <;>
    rcases radialMove_cases hτ hi s hy with ⟨hy', ey⟩ | ⟨q, hq, rfl, ey⟩ <;> rw [ex, ey] at e
  · exact e
  · exact absurd ⟨_, e.symm⟩ hx'
  · exact absurd ⟨_, e⟩ hy'
  · exact congrArg τ (radialShift_injOn (isRadialProfile_moveProfile s) hp hq (hi e))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- Away from the closed tube of radius `13 / 5` every move is the identity. -/
lemma radialMove_eventuallyEq {x : M} (hx : x ∉ range τ) (s : ℝ) :
    (fun q : ℝ × M => radialMove τ q.1 q.2) =ᶠ[𝓝 (s, x)] Prod.snd := by
  have hK : IsClosed (τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) (13 / 5))) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.continuous).isClosed
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (hK.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hx ⟨p, e⟩)] with q hq
  by_cases hq' : q.2 ∈ range τ
  · obtain ⟨p, hp⟩ := hq'
    rw [← hp, radialMove_apply hi]
    refine congrArg τ (radialShift_eq_self (moveProfile_of_le q.1 ?_))
    by_contra hle
    exact hq ⟨p, ⟨trivial, mem_closedBall_zero_iff.2 (not_le.1 hle).le⟩, hp⟩
  · rw [radialMove, if_neg hq']

include hτ hi ho in
/-- The moves are smooth in the point and the time and preserve the orientation. -/
lemma contMDiffAt_radialMove_and_preservesOrientationAt (s : ℝ) {x : M}
    (hx : x ∈ coreComplement τ) :
    ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun q : ℝ × M => radialMove τ q.1 q.2) (s, x) ∧
      PreservesOrientationAt o o (radialMove τ s) x := by
  by_cases hxr : x ∈ range τ
  swap
  · have h := radialMove_eventuallyEq hτ hi hxr s
    exact ⟨contMDiffAt_snd.congr_of_eventuallyEq h, (preservesOrientationAt_id x).congr
      ((continuous_const.prodMk continuous_id).tendsto x |>.eventually h)⟩
  obtain ⟨p, rfl⟩ := hxr
  have hp : p.2 ≠ 0 := fun h => (mem_coreComplement hτ.continuous).1 hx ⟨p.1, by rw [← h]⟩
  obtain ⟨hopen, hinv⟩ := isOpen_range_and_contMDiffOn_invFun hτ hi fun q => (ho q).bijective
  have hinvx : ContMDiffAt I ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun τ) (τ p) :=
    hinv.contMDiffAt (hopen.mem_nhds (mem_range_self p))
  have hl := leftInverse_invFun hi p
  have hpr : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
      (fun q : ℝ × M => (q.1, invFun τ q.2)) (s, τ p) :=
    contMDiffAt_fst.prodMk (hinvx.comp (f := Prod.snd) (s, τ p) contMDiffAt_snd)
  have hshift := contMDiffAt_radialShift_family (P := blendProfile id push)
    (x := (s, invFun τ (τ p))) (by rw [hl]; exact hp)
    (contDiffAt_blendProfile isRadialProfile_id (isRadialProfile_push.mono le_rfl (by norm_num))
      (by rw [hl]; exact norm_pos_iff.2 hp))
  refine ⟨((hτ _).comp (s, τ p) (hshift.comp (s, τ p) hpr)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (mem_range_self p))] with q hq
    simp only [comp_apply, radialMove, if_pos (show q.2 ∈ range τ from hq)]
  have he : radialMove τ s =ᶠ[𝓝 (τ p)] τ ∘ radialShift (moveProfile s) ∘ invFun τ := by
    filter_upwards [hopen.mem_nhds (mem_range_self p)] with y hy
    rw [radialMove, if_pos hy, comp_apply, comp_apply]
  have hs : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (radialShift (moveProfile s)) (invFun τ (τ p)) :=
    hl.symm ▸ contMDiffAt_radialShift (isRadialProfile_moveProfile s) hp
  have hinvo : PreservesOrientationAt o orientation (invFun τ) (τ p) := by
    refine PreservesOrientationAt.of_comp_right (ho p) ?_ (hinvx.mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp))
    rw [invFun_comp hi]
    exact preservesOrientationAt_id p
  refine (PreservesOrientationAt.comp (ho _) (PreservesOrientationAt.comp ?_ hinvo
      (hs.mdifferentiableAt (by simp)) (hinvx.mdifferentiableAt (by simp)))
      (hτ.mdifferentiableAt (by simp)) ((hs.comp _ hinvx).mdifferentiableAt (by simp))).congr he
  rw [hl]
  exact preservesOrientationAt_radialShift (isRadialProfile_moveProfile s) hp

include ho in
/-- The moves are a smooth family. -/
lemma contMDiff_coreMove :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun q : ℝ × coreComplement τ => coreMove hτ hi q.1 q.2 :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 fun q =>
    (contMDiffAt_radialMove_and_preservesOrientationAt hτ hi ho q.1 q.2.2).1.comp
      (f := fun q : ℝ × coreComplement τ => (q.1, (q.2 : M))) q
      ((contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)) q)

include ho in
/-- Each move is smooth. -/
lemma contMDiff_coreMove_member (s : ℝ) : ContMDiff I I ∞ (coreMove hτ hi s) :=
  (contMDiff_coreMove hτ hi ho).comp (contMDiff_const.prodMk contMDiff_id)

include ho in
/-- Each move preserves the orientation. -/
lemma isOrientationPreserving_coreMove (s : ℝ) :
    IsOrientationPreserving (o.restrict (coreComplement τ)) (o.restrict (coreComplement τ))
      (coreMove hτ hi s) := by
  have hsm : ∀ x : coreComplement τ, ContMDiffAt I I ∞ (radialMove τ s) x := fun x =>
    (contMDiffAt_radialMove_and_preservesOrientationAt hτ hi ho s x.2).1.comp
      (f := fun y : M => (s, y)) (x : M) (contMDiffAt_const.prodMk contMDiffAt_id)
  exact IsOrientationPreserving.codRestrict
    (fun x => (hsm x).comp x contMDiff_subtype_val.contMDiffAt)
    (fun x => (contMDiffAt_radialMove_and_preservesOrientationAt hτ hi ho s x.2).2.comp
      (o.isOrientationPreserving_restrict _ x) ((hsm x).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) _ _

/-- The blend of two profiles inside the meridian shell stays inside the moved link. -/
lemma blend_lt_moveProfile {ε r r' : ℝ} (hε : 0 < ε) (hr : ε ≤ r') (s : ℝ) :
    blendProfile (fun r => ε * tubeProfile r) tubeProfile (s, r) < moveProfile s r' := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have ha : ε * tubeProfile r < r' :=
    ((mul_lt_iff_lt_one_right hε).2 (tubeProfile_lt_one r)).trans_le hr
  have hb : tubeProfile r < push r' :=
    (tubeProfile_lt_one r).trans (by linarith [Skein.Torus.lt_push (hε.trans_le hr)])
  simp only [moveProfile, blendProfile, id]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left hb h, mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 h1)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The meridian shell lies off the pushed complement. -/
lemma disjoint_range_coreShift_coreMove :
    Disjoint (range (coreShift hτ hi isRadialProfile_tubeProfile))
      (range (coreMove hτ hi 1)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨x, e⟩
  replace e : radialMove τ 1 x = radialShell τ tubeProfile q := congrArg Subtype.val e
  rcases radialMove_cases hτ hi 1 x.2 with ⟨hx, ex⟩ | ⟨p, hp, -, ex⟩ <;> rw [ex] at e
  · exact hx ⟨_, e.symm⟩
  · have hn := congrArg (fun z : Circle × ℂ => ‖z.2‖) (hi e)
    obtain ⟨r, -, hr⟩ := exists_norm_radialShift_shell isRadialProfile_tubeProfile q
    simp only [norm_radialShift_snd (isRadialProfile_moveProfile 1) hp, hr] at hn
    have h := blend_lt_moveProfile (r := r) (norm_pos_iff.2 hp |> half_pos)
      (half_le_self (norm_nonneg _)) 1
    rw [hn] at h
    simp [blendProfile, Real.smoothTransition.one] at h

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The operator that pushes a skein away from the core and puts a skein of the torus inside. -/
def coreUnion : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R]
      SkeinModule (o.restrict (coreComplement τ)) R A :=
  SkeinModule.union₂ R A (contMDiff_coreShift hτ hi isRadialProfile_tubeProfile)
    (coreShift_injective hτ hi isRadialProfile_tubeProfile)
    (isOrientationPreserving_coreShift hτ hi ho isRadialProfile_tubeProfile)
    (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
    (isOrientationPreserving_coreMove hτ hi ho 1) (disjoint_range_coreShift_coreMove hτ hi)

/-- The operator that pushes a skein away from the core and adds a meridian inside. -/
def coreMeridianAction :
    SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R]
      SkeinModule (o.restrict (coreComplement τ)) R A :=
  coreUnion hτ hi ho R A (SkeinAlgebra.mk Skein.Torus.orientation R A meridianFlat)

/-- On a link outside a tube the operator of a link of the shell puts that link into the tube. -/
theorem coreUnion_mk (K : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval))
    {L U : FramedLink I (coreComplement τ)} {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ p : Circle × ℂ, ‖p.2‖ < ε → τ p ∉ Subtype.val '' L.image)
    (hU : U.support = (K.map (contMDiff_coreShift hτ hi (isRadialProfile_tubeProfile.const_mul hε))
      (coreShift_injective hτ hi _)
      (isOrientationPreserving_coreShift hτ hi ho _).injective_mfderiv).support ∪ L.support) :
    coreUnion hτ hi ho R A (SkeinAlgebra.mk Skein.Torus.orientation R A K)
        (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U := by
  set hp : IsRadialProfile 0 fun r => ε * tubeProfile r := isRadialProfile_tubeProfile.const_mul hε
  have hb := fun s => hp.blend isRadialProfile_tubeProfile s
  have hd : ∀ s, Disjoint (coreShift hτ hi (hb s) '' K.image)
      (coreMove hτ hi s '' L.image) := fun s => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨x, hxL, e⟩
    replace e : radialMove τ s x =
        radialShell τ (fun r => blendProfile (fun r => ε * tubeProfile r) tubeProfile (s, r)) q :=
      congrArg Subtype.val e
    rcases radialMove_cases hτ hi s x.2 with ⟨hx, ex⟩ | ⟨p, hp', hpx, ex⟩ <;> rw [ex] at e
    · exact hx ⟨_, e.symm⟩
    · have hn := congrArg (fun z : Circle × ℂ => ‖z.2‖) (hi e)
      obtain ⟨r, -, hr⟩ := exists_norm_radialShift_shell (hb s) q
      simp only [norm_radialShift_snd (isRadialProfile_moveProfile s) hp', hr] at hn
      exact (blend_lt_moveProfile (r := r) hε
        (not_lt.1 fun hlt => hL p hlt ⟨x, hxL, hpx.symm⟩) s).ne hn.symm
  have e0 : coreShift hτ hi (hb 0) = coreShift hτ hi hp :=
    funext fun q => Subtype.ext (by simp [coreShift, blendProfile_zero])
  have e1 : coreShift hτ hi (hb 1) = coreShift hτ hi isRadialProfile_tubeProfile :=
    funext fun q => Subtype.ext (by simp [coreShift, blendProfile_one])
  have e0' : coreMove hτ hi 0 = id := funext fun x => Subtype.ext (radialMove_zero _)
  have hfam : ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) I ∞
      fun q : ℝ × (Torus × openUnitInterval) => coreShift hτ hi (hb q.1) q.2 :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 fun q =>
      (hτ _).comp q ((contMDiffAt_radialShift_family (x := (q.1, shell q.2))
          (shell_snd_ne_zero q.2) (contDiffAt_blendProfile hp isRadialProfile_tubeProfile
            (norm_pos_iff.2 (shell_snd_ne_zero q.2)))).comp
        (f := fun q : ℝ × (Torus × openUnitInterval) => (q.1, shell q.2)) q
        ((contMDiff_fst.prodMk (contMDiff_shell.comp contMDiff_snd)) q))
  have hends : ∀ (f : Torus × openUnitInterval → coreComplement τ)
      (hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ f) (hfi : Injective f)
      (hfd : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f x))
      (g : coreComplement τ → coreComplement τ) (hg : ContMDiff I I ∞ g) (hgi : Injective g)
      (hgd : ∀ x, Injective (mfderiv I I g x)) (s : ℝ),
      coreShift hτ hi (hb s) = f → coreMove hτ hi s = g →
      Disjoint (K.map hf hfi hfd).image (L.map hg hgi hgd).image := by
    rintro _ hf hfi hfd _ hg hgi hgd s rfl rfl
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hd s
  have hid : ∀ x, Injective (mfderiv I I (id : coreComplement τ → coreComplement τ) x) := fun x =>
      by
    rw [mfderiv_id]; exact injective_id
  have hiso := FramedLink.isIsotopic_union_families K L
    (g := fun s => coreShift hτ hi (hb s)) (g' := coreMove hτ hi) hfam
    (contMDiff_coreMove hτ hi ho) (fun s => coreShift_injective hτ hi _)
    (coreMove_injective hτ hi)
    (fun s => (isOrientationPreserving_coreShift hτ hi ho _).injective_mfderiv)
    (fun s => (isOrientationPreserving_coreMove hτ hi ho s).injective_mfderiv) hd e0 e1 e0' rfl
    (hf₀ := contMDiff_coreShift hτ hi hp) (hi₀ := coreShift_injective hτ hi hp)
    (hd₀ := (isOrientationPreserving_coreShift hτ hi ho hp).injective_mfderiv)
    (hf₁ := contMDiff_coreShift hτ hi isRadialProfile_tubeProfile)
    (hi₁ := coreShift_injective hτ hi isRadialProfile_tubeProfile)
    (hd₁ := (isOrientationPreserving_coreShift hτ hi ho
      isRadialProfile_tubeProfile).injective_mfderiv)
    (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
    (hf₁' := contMDiff_coreMove_member hτ hi ho 1) (hi₁' := coreMove_injective hτ hi 1)
    (hd₁' := (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv)
    (hends _ _ _ _ _ _ _ _ 0 e0 e0') (hends _ _ _ _ _ _ _ _ 1 e1 rfl)
  rw [coreUnion, SkeinAlgebra.mk]
  erw [SkeinModule.union₂_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ (.symm _ _ hiso)
    (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_union, FramedLink.support_map L, tangentMap_id, image_id, hU]

/-- On a link with a meridian nearer to the core than itself the operator adds that meridian. -/
theorem coreMeridianAction_mk {L U : FramedLink I (coreComplement τ)} {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ p : Circle × ℂ, ‖p.2‖ ≤ ε → τ p ∉ Subtype.val '' L.image)
    (hU : (KnotPolynomial.coreMeridian hτ hi ho hε).IsDisjointUnion L U) :
    coreMeridianAction hτ hi ho R A (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U :=
  coreUnion_mk hτ hi ho R A meridianFlat hε (fun p h => hL p h.le) hU.2

end Canon.SolidTorus

end
