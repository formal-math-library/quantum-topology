import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.TorusAction
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Shadow
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop

/-!
# Skeins of the torus next to the core and functionals with a shadow

Putting skeins of the torus next to the core one after the other is putting their product. It
commutes with threading, so it preserves the functionals with a given shadow, and a curve of the
torus threaded by `T_N` takes their values to minus the character at that curve.

## Main results

* `Canon.SolidTorus.coreUnion_coreUnion`
* `Canon.SolidTorus.coreUnion_threadBeside`
* `Canon.Skein.HasShadowAlong.comp_coreUnion`
* `Canon.Skein.HasShadowAlong.apply_coreUnion_aeval`
-/

noncomputable section

open Set Function Polynomial
open Canon.Skein (thickeningOrientation)
open Canon.Skein.Torus (push)
open scoped Manifold ContDiff Topology

namespace Canon

namespace SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving orientation o τ) {R : Type*} [CommRing R] (A : Rˣ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ hi in
/-- A point of a shifted shell that lies on another has the distance of both. -/
lemma exists_profile_eq_of_coreShift_eq {b b' : ℝ} {ρ ρ' : ℝ → ℝ} (h : IsRadialProfile b ρ)
    (h' : IsRadialProfile b' ρ') {q q' : Torus × openUnitInterval}
    (e : coreShift hτ hi h q = coreShift hτ hi h' q') : ∃ r > 0, ∃ r' > 0, ρ r = ρ' r' := by
  obtain ⟨r, hr, er⟩ := exists_norm_radialShift_shell h q
  obtain ⟨r', hr', er'⟩ := exists_norm_radialShift_shell h' q'
  exact ⟨r, hr, r', hr',
    by rw [← er, ← er', hi (congrArg Subtype.val e : τ _ = τ _)]⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The last move composed with a shifted shell is the shell pushed further. -/
lemma coreMove_coreShift {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ) :
    coreMove hτ hi 1 ∘ coreShift hτ hi h =
      coreShift hτ hi (isRadialProfile_push.comp h) := by
  funext q
  refine Subtype.ext ((radialMove_apply hi 1 _).trans (congrArg τ ?_))
  rw [radialShift_comp h _ (shell_snd_ne_zero q)]
  exact congrFun (congrArg radialShift
    (funext fun r => congrFun (blendProfile_one id push) (ρ r))) _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A shifted shell at the upper half of the thickened torus. -/
lemma coreShift_raise (q : Torus × openUnitInterval) :
    coreShift hτ hi isRadialProfile_tubeProfile (Skein.raise q) =
      coreShift hτ hi (isRadialProfile_tubeProfile.comp isRadialProfile_tubeProfile) q := by
  refine Subtype.ext (congrArg τ ?_)
  rw [show shell (Skein.raise q) = radialShift tubeProfile (shell q) from
    (congrFun shell_comp_raise q).trans (tube_eq_radialShift (shell_snd_ne_zero q)),
    radialShift_comp isRadialProfile_tubeProfile _ (shell_snd_ne_zero q)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A shifted shell at the lower half of the thickened torus. -/
lemma coreShift_lower (q : Torus × openUnitInterval) :
    coreShift hτ hi isRadialProfile_tubeProfile (Skein.lower q) =
      coreShift hτ hi (isRadialProfile_tubeProfile.comp isRadialProfile_lowerProfile) q := by
  refine Subtype.ext (congrArg τ ?_)
  rw [shell_lower_eq_radialShift,
    radialShift_comp isRadialProfile_lowerProfile _ (shell_snd_ne_zero q)]

omit [I.Boundaryless] in
include ho in
/-- A link of the shell slides between two profiles beside a link off all the shells between. -/
lemma mk_shell_union_eq {b : ℝ} {ρ ρ' : ℝ → ℝ} (h : IsRadialProfile b ρ)
    (h' : IsRadialProfile b ρ') (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (Torus × openUnitInterval)) (C : FramedLink I (coreComplement τ))
    (hd : ∀ s, Disjoint (range (coreShift hτ hi (h.blend h' s))) C.image) (e₀) (e₁) :
    SkeinModule.mk (o.restrict (coreComplement τ)) R A
        ((L.map (contMDiff_coreShift hτ hi h) (coreShift_injective hτ hi h)
          (isOrientationPreserving_coreShift hτ hi ho h).injective_mfderiv).union C e₀) =
      SkeinModule.mk _ R A
        ((L.map (contMDiff_coreShift hτ hi h') (coreShift_injective hτ hi h')
          (isOrientationPreserving_coreShift hτ hi ho h').injective_mfderiv).union C e₁) := by
  have hfam : ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) I ∞
      fun q : ℝ × (Torus × openUnitInterval) => coreShift hτ hi (h.blend h' q.1) q.2 :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 fun q =>
      (hτ _).comp q ((contMDiffAt_radialShift_family (x := (q.1, shell q.2))
          (shell_snd_ne_zero q.2) (contDiffAt_blendProfile h h'
            (norm_pos_iff.2 (shell_snd_ne_zero q.2)))).comp
        (f := fun q : ℝ × (Torus × openUnitInterval) => (q.1, shell q.2)) q
        ((contMDiff_fst.prodMk (contMDiff_shell.comp contMDiff_snd)) q))
  have hid : ∀ x, Injective (mfderiv I I (id : coreComplement τ → coreComplement τ) x) :=
    fun x => by rw [mfderiv_id]; exact injective_id
  have hmap : (C.map contMDiff_id injective_id hid).support = C.support := by
    rw [FramedLink.support_map, tangentMap_id, image_id]
  have hC : (C.map contMDiff_id injective_id hid).image = C.image := by
    rw [FramedLink.image_map, image_id]
  have hiso := FramedLink.isIsotopic_union_families L C
    (g := fun s => coreShift hτ hi (h.blend h' s)) (g' := fun _ => id) hfam contMDiff_snd
    (fun s => coreShift_injective hτ hi _) (fun _ => injective_id)
    (fun s => (isOrientationPreserving_coreShift hτ hi ho _).injective_mfderiv) (fun _ => hid)
    (fun s => by rw [image_id]; exact (hd s).mono_left (image_subset_range _ _))
    (f₀ := coreShift hτ hi h) (f₁ := coreShift hτ hi h')
    (funext fun q => Subtype.ext (by simp [coreShift, blendProfile_zero]))
    (funext fun q => Subtype.ext (by simp [coreShift, blendProfile_one])) rfl rfl
    (hf₀ := contMDiff_coreShift hτ hi h) (hi₀ := coreShift_injective hτ hi h)
    (hd₀ := (isOrientationPreserving_coreShift hτ hi ho h).injective_mfderiv)
    (hf₁ := contMDiff_coreShift hτ hi h') (hi₁ := coreShift_injective hτ hi h')
    (hd₁ := (isOrientationPreserving_coreShift hτ hi ho h').injective_mfderiv)
    (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
    (hf₁' := contMDiff_id) (hi₁' := injective_id) (hd₁' := hid)
    (by rwa [hC]) (by rwa [hC])
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
    (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ hiso
      (FramedLink.isIsotopic_of_support_eq ?_))) <;>
    simp only [FramedLink.support_union, hmap]

include ho in
/-- A link keeps its class beside a link off the pushed complement when the push is undone. -/
lemma mk_union_coreMove_eq (S : FramedLink I (coreComplement τ))
    (K : FramedLink I (coreComplement τ))
    {ρ : ℝ} (hρ : ρ ≤ 1) (hS : ∀ x ∈ S.image, ∃ p : Circle × ℂ, ‖p.2‖ < ρ ∧ τ p = (x : M))
    (e₀) (e₁) :
    SkeinModule.mk (o.restrict (coreComplement τ)) R A
        (S.union ((K.map (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
            (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv).map
          (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
          (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv) e₀) =
      SkeinModule.mk _ R A
        (S.union (K.map (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
          (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv) e₁) := by
  set g := coreMove hτ hi 1
  have hg := contMDiff_coreMove_member hτ hi ho 1
  have hgd := (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv
  have hid : ∀ x, Injective (mfderiv I I (id : coreComplement τ → coreComplement τ) x) :=
    fun x => by rw [mfderiv_id]; exact injective_id
  have hk : ContMDiff (𝓘(ℝ).prod I) I ∞
      fun q : ℝ × coreComplement τ => g (coreMove hτ hi (1 - q.1) q.2) :=
    hg.comp ((contMDiff_coreMove hτ hi ho).comp
      (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have hkd : ∀ s x, Injective (mfderiv I I (g ∘ coreMove hτ hi s) x) := fun s x => by
    rw [mfderiv_comp x (hg.mdifferentiableAt (by simp))
      ((contMDiff_coreMove_member hτ hi ho s).mdifferentiableAt (by simp))]
    exact (hgd _).comp ((isOrientationPreserving_coreMove hτ hi ho s).injective_mfderiv x)
  have hfar : Disjoint S.image (range g) := by
    refine disjoint_left.2 ?_
    rintro x hx ⟨y, e⟩
    obtain ⟨p, hp, hpx⟩ := hS x hx
    replace e : radialMove τ 1 y = τ p := (congrArg Subtype.val e).trans hpx.symm
    rcases radialMove_cases hτ hi 1 y.2 with ⟨hy, ey⟩ | ⟨p', hp', -, ey⟩ <;> rw [ey] at e
    · exact hy ⟨p, e.symm⟩
    · have hn := congrArg (fun z : Circle × ℂ => ‖z.2‖) (hi e)
      simp only [norm_radialShift_snd (isRadialProfile_moveProfile 1) hp'] at hn
      rw [show moveProfile 1 ‖p'.2‖ = push ‖p'.2‖ from congrFun (blendProfile_one id push) _] at hn
      linarith [Skein.Torus.lt_push (norm_pos_iff.2 hp')]
  have hS' : (S.map contMDiff_id injective_id hid).image = S.image := by
    rw [FramedLink.image_map, image_id]
  have hgg : ContMDiff I I ∞ (g ∘ g) := hg.comp hg
  have himg : (K.map hgg ((coreMove_injective hτ hi 1).comp (coreMove_injective hτ hi 1))
      (hkd 1)).image ⊆ range g := by
    rw [FramedLink.image_map]; rintro _ ⟨x, -, rfl⟩; exact mem_range_self _
  have hiso := FramedLink.isIsotopic_union_families S K (g := fun _ => id)
    (g' := fun s => g ∘ coreMove hτ hi (1 - s)) contMDiff_snd hk (fun _ => injective_id)
    (fun s => (coreMove_injective hτ hi 1).comp (coreMove_injective hτ hi _)) (fun _ => hid)
    (fun s => hkd _) (fun s => by
      rw [image_id]
      exact hfar.mono_right ((image_subset_range _ _).trans (range_comp_subset_range _ _)))
    rfl rfl (f₀' := g ∘ g) (f₁' := g) (by simp [g])
    (by funext x; exact congrArg g
          (Subtype.ext ((congrArg (radialMove τ · (x : M)) (sub_self 1)).trans
      (radialMove_zero _))))
    (hf₀ := contMDiff_id) (hi₀ := injective_id) (hd₀ := hid)
    (hf₁ := contMDiff_id) (hi₁ := injective_id) (hd₁ := hid)
    (hf₀' := hgg) (hi₀' := (coreMove_injective hτ hi 1).comp (coreMove_injective hτ hi 1))
    (hd₀' := hkd 1) (hf₁' := hg) (hi₁' := coreMove_injective hτ hi 1) (hd₁' := hgd)
    (by rw [hS']; exact hfar.mono_right himg)
    (by rw [hS']; exact hfar.mono_right
          (by rw [FramedLink.image_map]; exact image_subset_range _ _))
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
    (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ hiso
      (FramedLink.isIsotopic_of_support_eq ?_)))
  · simp only [FramedLink.support_union, FramedLink.support_map, tangentMap_id, image_id,
      image_image]
    congr 1
    exact image_congr fun v _ => (tangentMap_comp_at v (hg.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))).symm
  · simp only [FramedLink.support_union, FramedLink.support_map, tangentMap_id, image_id]
    rfl

/-- A convex combination of two numbers below a third is below it. -/
lemma blend_lt {a b c : ℝ} (s : ℝ) (ha : a < c) (hb : b < c) :
    (1 - Real.smoothTransition s) * a + Real.smoothTransition s * b < c := by
  rcases (Real.smoothTransition.nonneg s).eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left hb h, Real.smoothTransition.le_one s,
      mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 (Real.smoothTransition.le_one s))]

/-- A convex combination of two numbers above a third is above it. -/
lemma lt_blend {a b c : ℝ} (s : ℝ) (ha : c < a) (hb : c < b) :
    c < (1 - Real.smoothTransition s) * a + Real.smoothTransition s * b := by
  linarith [blend_lt s (neg_lt_neg ha) (neg_lt_neg hb)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A shell with the profile of a bound below the pushes of the pushes misses the twice pushed
complement. -/
lemma disjoint_range_coreShift_coreMove_coreMove {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ)
    (hlt : ∀ r r', 0 < r → 0 < r' → ρ r < push (push r')) :
    Disjoint (range (coreShift hτ hi h)) (range (coreMove hτ hi 1 ∘ coreMove hτ hi 1)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨y, e⟩
  replace e : radialMove τ 1 (coreMove hτ hi 1 y) = τ (radialShift ρ (shell q)) :=
    congrArg Subtype.val e
  rcases radialMove_cases hτ hi 1 (coreMove hτ hi 1 y).2 with ⟨hy, ey⟩ | ⟨p, hp, hpy, ey⟩ <;>
    rw [ey] at e
  · exact hy ⟨_, e.symm⟩
  rcases radialMove_cases hτ hi 1 y.2 with ⟨hy, ey'⟩ | ⟨p', hp', -, ey'⟩ <;>
    replace hpy : τ p = radialMove τ 1 y := hpy <;> rw [ey'] at hpy
  · exact hy ⟨_, hpy⟩
  obtain ⟨r, hr, er⟩ := exists_norm_radialShift_shell h q
  refine (hlt r ‖p'.2‖ hr (norm_pos_iff.2 hp')).ne ?_
  rw [← er, ← hi e, norm_radialShift_snd (isRadialProfile_moveProfile 1) hp, hi hpy,
    norm_radialShift_snd (isRadialProfile_moveProfile 1) hp']
  simp [moveProfile, blendProfile, Real.smoothTransition.one]

/-- A link of the torus on a shifted shell. -/
abbrev put {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    FramedLink I (coreComplement τ) :=
  L.map (contMDiff_coreShift hτ hi h) (coreShift_injective hτ hi h)
    (isOrientationPreserving_coreShift hτ hi ho h).injective_mfderiv

omit [I.Boundaryless] in
/-- A shifted link lies on its shell. -/
lemma image_put_subset {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    (put hτ hi ho h L).image ⊆ range (coreShift hτ hi h) := by
  rw [FramedLink.image_map]
  exact image_subset_range _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Links on two shells that lie at different distances are disjoint. -/
lemma disjoint_coreShift {b b' : ℝ} {ρ ρ' : ℝ → ℝ} (h : IsRadialProfile b ρ)
    (h' : IsRadialProfile b' ρ') (hlt : ∀ r r', 0 < r → 0 < r' → ρ r < ρ' r') :
    Disjoint (range (coreShift hτ hi h)) (range (coreShift hτ hi h')) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨q', e⟩
  obtain ⟨r, hr, r', hr', e⟩ := exists_profile_eq_of_coreShift_eq hτ hi h h' e.symm
  exact (hlt r r' hr hr').ne e

omit [I.Boundaryless] in
include ho in
/-- Two links next to the core slide into the two halves of the inner shell beside a link that is
pushed twice. -/
lemma mk_put_union_put_eq
    (P Q : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval))
    (K : FramedLink I (coreComplement τ))
    (hK : K.image ⊆ range (coreMove hτ hi 1 ∘ coreMove hτ hi 1)) (d₀) (d₀') (d₁) (d₁') :
    SkeinModule.mk (o.restrict (coreComplement τ)) R A
        ((put hτ hi ho isRadialProfile_tubeProfile P).union
          ((put hτ hi ho (isRadialProfile_push.comp isRadialProfile_tubeProfile) Q).union K d₀)
          d₀') =
      SkeinModule.mk _ R A
        (((put hτ hi ho (isRadialProfile_tubeProfile.comp isRadialProfile_tubeProfile) P).union
          (put hτ hi ho (isRadialProfile_tubeProfile.comp isRadialProfile_lowerProfile) Q) d₁).union
          K d₁') := by
  have ht := isRadialProfile_tubeProfile
  have hu := ht.comp ht
  have hl := ht.comp isRadialProfile_lowerProfile
  have hp := (isRadialProfile_push.comp ht).mono le_rfl (show (0 : ℝ) ≤ 12 / 5 by norm_num)
  have hpp : ∀ {r r'}, 0 < r → 0 < r' → push (tubeProfile r) < push (push r') :=
    fun {r r'} hr hr' => isRadialProfile_push.strictMonoOn (ht.pos hr)
      (isRadialProfile_push.pos hr')
      (by linarith [Skein.Torus.lt_push hr', tubeProfile_lt_one r])
  have htl : ∀ {r r'}, 0 < r → 0 < r' →
      tubeProfile (tubeProfile r) < tubeProfile (lowerProfile r') := fun {r r'} hr hr' =>
    ht.strictMonoOn (ht.pos hr) (isRadialProfile_lowerProfile.pos hr')
      ((tubeProfile_lt_one r).trans (isRadialProfile_lowerProfile.lt r' hr'))
  have hone : ∀ {r}, 0 < r → (1 : ℝ) < push r := fun hr => by
    linarith [Skein.Torus.lt_push hr]
  have hK' : ∀ {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ),
      (∀ r r', 0 < r → 0 < r' → ρ r < push (push r')) →
        Disjoint (range (coreShift hτ hi h)) K.image := fun h hlt =>
    (disjoint_range_coreShift_coreMove_coreMove hτ hi h hlt).mono_right hK
  -- the inner link contracts
  let C₁ := (put hτ hi ho (isRadialProfile_push.comp ht) Q).union K d₀
  have dP : ∀ s, Disjoint (range (coreShift hτ hi (ht.blend hu s))) C₁.image := fun s => by
    rw [FramedLink.image_union, disjoint_union_right]
    refine ⟨(disjoint_coreShift hτ hi _ _ fun r r' _ hr' => ?_).mono_right
      (image_put_subset hτ hi ho _ Q), hK' _ fun r r' _ hr' => ?_⟩ <;>
      refine blend_lt s ((tubeProfile_lt_one _).trans ?_) ((tubeProfile_lt_one _).trans ?_)
    exacts [hone (ht.pos hr'), hone (ht.pos hr'), hone (isRadialProfile_push.pos hr'),
      hone (isRadialProfile_push.pos hr')]
  have du : Disjoint (put hτ hi ho hu P).image C₁.image := by
    refine Disjoint.mono_left (image_put_subset hτ hi ho hu P) ?_
    convert dP 1 using 3
    exact _root_.funext fun r => by simp [blendProfile, Real.smoothTransition.one]
  refine (mk_shell_union_eq hτ hi ho A ht hu P C₁ dP d₀' du).trans ?_
  -- then the middle one
  have dPK : Disjoint (put hτ hi ho hu P).image K.image :=
    du.mono_right (by rw [FramedLink.image_union]; exact subset_union_right)
  let C₂ := (put hτ hi ho hu P).union K dPK
  have dQ : ∀ s, Disjoint (range (coreShift hτ hi (hp.blend hl s))) C₂.image := fun s => by
    rw [FramedLink.image_union, disjoint_union_right]
    refine ⟨(disjoint_coreShift hτ hi hu (hp.blend hl s) fun r r' hr hr' => ?_).symm.mono_right
      (image_put_subset hτ hi ho hu P), hK' _ fun r r' hr hr' => ?_⟩
    · exact lt_blend s ((tubeProfile_lt_one _).trans (hone (ht.pos hr'))) (htl hr hr')
    · exact blend_lt s (hpp hr hr')
          ((tubeProfile_lt_one _).trans (hone (isRadialProfile_push.pos hr')))
  have hends : ∀ s {ρ : ℝ → ℝ} (h : IsRadialProfile 0 ρ),
      coreShift hτ hi (hp.blend hl s) = coreShift hτ hi h →
        Disjoint (put hτ hi ho h Q).image C₂.image := fun s _ h e =>
    Disjoint.mono_left (image_put_subset hτ hi ho h Q) (e ▸ dQ s)
  have e₀ := hends 0 hp (funext fun q => Subtype.ext (by simp [coreShift, blendProfile_zero]))
  have e₁ := hends 1 hl (funext fun q => Subtype.ext (by simp [coreShift, blendProfile_one]))
  refine ((SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)).trans
    (mk_shell_union_eq hτ hi ho A hp hl Q C₂ dQ e₀ e₁)).trans
      (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  · simp only [C₁, C₂, FramedLink.support_union]
    exact union_left_comm _ _ _
  · simp only [C₂, FramedLink.support_union]
    rw [union_left_comm, union_assoc]

/-- Skeins of the torus put next to the core one after the other are their product put there. -/
theorem coreUnion_coreUnion (y z : SkeinAlgebra Skein.Torus.orientation R A)
    (x : SkeinModule (o.restrict (coreComplement τ)) R A) :
    coreUnion hτ hi ho R A y (coreUnion hτ hi ho R A z x) =
      coreUnion hτ hi ho R A (y * z) x := by
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      ha, hb]
  | hmk r P =>
  induction z using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]
  | hmk s Q =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply,
    SkeinAlgebra.mk_mul_mk]
  congr 2
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk t K =>
  simp only [map_smul]
  congr 1
  rw [coreUnion]
  change SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A P)
      (SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A Q) (SkeinModule.mk _ R A K)) =
    SkeinModule.union₂ R A _ _ _ _ _ _ _ (SkeinModule.mk _ R A (P.stack Q))
      (SkeinModule.mk _ R A K)
  rw [SkeinModule.union₂_mk, SkeinModule.union₂_mk, SkeinModule.union₂_mk]
  have hg := contMDiff_coreMove_member hτ hi ho 1
  have hgi := coreMove_injective hτ hi 1
  have hgd := (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv
  have ht := isRadialProfile_tubeProfile
  have hpush := isRadialProfile_push.comp ht
  let K₂ := (K.map hg hgi hgd).map hg hgi hgd
  have hfg := disjoint_range_coreShift_coreMove hτ hi
  have hK : K₂.image ⊆ range (coreMove hτ hi 1 ∘ coreMove hτ hi 1) := by
    rw [FramedLink.image_map, FramedLink.image_map, ← image_comp]
    exact image_subset_range _ _
  have hlt : ∀ {ρ : ℝ → ℝ}, (∀ r, ρ r < 1) → ∀ r r', 0 < r → 0 < r' → ρ r < push (push r') :=
    fun h r r' _ hr' => (h r).trans
      (by linarith [Skein.Torus.lt_push (isRadialProfile_push.pos hr')])
  have hfar : ∀ {b : ℝ} {ρ : ℝ → ℝ} (h : IsRadialProfile b ρ) L,
      (∀ r, ρ r < 1) → Disjoint (put hτ hi ho h L).image K₂.image := fun h L h1 =>
    (disjoint_range_coreShift_coreMove_coreMove hτ hi h (hlt h1)).mono
      (image_put_subset hτ hi ho h L) hK
  have d₀ : Disjoint (put hτ hi ho hpush Q).image K₂.image :=
    (disjoint_range_coreShift_coreMove_coreMove hτ hi hpush fun r r' hr hr' =>
      isRadialProfile_push.strictMonoOn (ht.pos hr) (isRadialProfile_push.pos hr')
        (by linarith [Skein.Torus.lt_push hr', tubeProfile_lt_one r])).mono
      (image_put_subset hτ hi ho hpush Q) hK
  have d₀' : Disjoint (put hτ hi ho ht P).image
      ((put hτ hi ho hpush Q).union K₂ d₀).image := by
    rw [FramedLink.image_union, disjoint_union_right]
    exact ⟨(disjoint_coreShift hτ hi ht hpush fun r r' _ hr' => by
      have := Skein.Torus.lt_push (ht.pos hr')
      show tubeProfile r < push (tubeProfile r')
      linarith [tubeProfile_lt_one r]).mono
        (image_put_subset hτ hi ho ht P) (image_put_subset hτ hi ho hpush Q),
      hfar ht P tubeProfile_lt_one⟩
  have d₁ : Disjoint (put hτ hi ho (ht.comp ht) P).image
      (put hτ hi ho (ht.comp isRadialProfile_lowerProfile) Q).image :=
    (disjoint_coreShift hτ hi (ht.comp ht) (ht.comp isRadialProfile_lowerProfile)
      fun r r' hr hr' => ht.strictMonoOn (ht.pos hr) (isRadialProfile_lowerProfile.pos hr')
        ((tubeProfile_lt_one r).trans (isRadialProfile_lowerProfile.lt r' hr'))).mono
      (image_put_subset hτ hi ho _ P) (image_put_subset hτ hi ho _ Q)
  have d₁' : Disjoint ((put hτ hi ho (ht.comp ht) P).union
      (put hτ hi ho (ht.comp isRadialProfile_lowerProfile) Q) d₁).image K₂.image := by
    rw [FramedLink.image_union, disjoint_union_left]
    exact ⟨hfar _ P fun _ => tubeProfile_lt_one _, hfar _ Q fun _ => tubeProfile_lt_one _⟩
  have dS : ∀ L : FramedLink I (coreComplement τ),
      Disjoint (put hτ hi ho ht (P.stack Q)).image (L.map hg hgi hgd).image := fun L =>
    hfg.mono (image_put_subset hτ hi ho ht _)
      (by rw [FramedLink.image_map]; exact image_subset_range _ _)
  refine (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)).trans
    ((mk_put_union_put_eq hτ hi ho A P Q K₂ hK d₀ d₀' d₁ d₁').trans
      ((SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)).trans
        (mk_union_coreMove_eq hτ hi ho A (put hτ hi ho ht (P.stack Q)) K le_rfl
          (fun x hx => ?_) (dS _) (dS K))))
  · simp only [K₂, put, FramedLink.support_union, FramedLink.support_map, image_union, image_image]
    congr 2
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at v (hg.mdifferentiableAt (by simp))
      ((contMDiff_coreShift hτ hi ht).mdifferentiableAt (by simp)), coreMove_coreShift]
  · simp only [K₂, put, FramedLink.stack, FramedLink.support_union, FramedLink.support_map,
      image_union, image_image]
    congr 2 <;> refine image_congr fun v _ => ?_ <;>
      rw [← tangentMap_comp_at v ((contMDiff_coreShift hτ hi ht).mdifferentiableAt (by simp))]
    · exact congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f v)
        (funext fun q => (coreShift_raise hτ hi q).symm)
    · exact Skein.contMDiff_raise.mdifferentiableAt (by simp)
    · exact congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I f v)
        (funext fun q => (coreShift_lower hτ hi q).symm)
    · exact Skein.contMDiff_lower.mdifferentiableAt (by simp)
  · obtain ⟨q, rfl⟩ := image_put_subset hτ hi ho ht _ hx
    obtain ⟨r, -, hr⟩ := exists_norm_radialShift_shell ht q
    exact ⟨_, hr ▸ tubeProfile_lt_one r, rfl⟩

/-- Putting a link of the torus next to the core commutes with threading. -/
theorem coreUnion_threadBeside [Nontrivial R] (T : Polynomial R)
    (U : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval))
    (L K : FramedLink I (coreComplement τ)) (hd : Disjoint L.image K.image) :
    ∃ L' K' : FramedLink I (coreComplement τ), ∃ hd' : Disjoint L'.image K'.image,
      K' = K.map (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
        (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv ∧
      coreUnion hτ hi ho R A (SkeinAlgebra.mk Skein.Torus.orientation R A U)
          (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A L' ∧
      coreUnion hτ hi ho R A (SkeinAlgebra.mk Skein.Torus.orientation R A U)
          (SkeinModule.threadBeside (o.restrict (coreComplement τ)) A T L K hd) =
        SkeinModule.threadBeside (o.restrict (coreComplement τ)) A T L' K' hd' := by
  have hg := contMDiff_coreMove_member hτ hi ho 1
  have hgi := coreMove_injective hτ hi 1
  have hgd := (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv
  have hfg := disjoint_range_coreShift_coreMove hτ hi
  let U' := U.map (contMDiff_coreShift hτ hi isRadialProfile_tubeProfile)
    (coreShift_injective hτ hi isRadialProfile_tubeProfile)
    (isOrientationPreserving_coreShift hτ hi ho isRadialProfile_tubeProfile).injective_mfderiv
  have hU : ∀ P : FramedLink I (coreComplement τ), Disjoint U'.image (P.map hg hgi hgd).image :=
    fun P => hfg.mono (by rw [FramedLink.image_map]; exact image_subset_range _ _)
      (by rw [FramedLink.image_map]; exact image_subset_range _ _)
  have hd' : Disjoint (U'.union (L.map hg hgi hgd) (hU L)).image (K.map hg hgi hgd).image := by
    rw [FramedLink.image_union, disjoint_union_left]
    refine ⟨hU K, ?_⟩
    rw [FramedLink.image_map, FramedLink.image_map]
    exact (disjoint_image_iff hgi).2 hd
  refine ⟨_, _, hd', rfl, SkeinModule.union₂_mk .., ?_⟩
  have hLK : Disjoint U'.image ((L.union K hd).map hg hgi hgd).image := hU _
  have hX : (SkeinAlgebra.mk Skein.Torus.orientation R A U : SkeinAlgebra _ R A) =
      SkeinModule.threadEach (thickeningOrientation Skein.Torus.orientation) A U fun _ => X :=
    (SkeinModule.threadEach_X U).symm
  rw [hX]
  refine (SkeinModule.threadEach_union_map U (L.union K hd) (fun _ => X)
    (Fin.append (fun _ => X) fun _ => T) _ _ _ _ _ _ hfg hLK).symm.trans ?_
  let n := U.numComponents
  let e : Fin (n + (L.numComponents + K.numComponents)) ≃
      Fin (n + L.numComponents + K.numComponents) := finCongr (Nat.add_assoc _ _ _).symm
  refine ((SkeinModule.threadEach_of_band_eq (K := U'.union ((L.union K hd).map hg hgi hgd) hLK)
    (K' := (U'.union (L.map hg hgi hgd) (hU L)).union (K.map hg hgi hgd) hd') e
    (fun _ => false) (fun c t => ?_)
    (Fin.append (fun _ => X) (Fin.append (fun _ => X) fun _ => T))).symm).trans ?_
  · show Fin.append (Fin.append U'.band (L.map hg hgi hgd).band) (K.map hg hgi hgd).band (e c) t =
      Fin.append U'.band ((L.union K hd).map hg hgi hgd).band c t
    refine (congrFun (congrFun (Fin.append_assoc _ _ _) (e c)) t).trans ?_
    refine congrFun (congrFun (congrArg (Fin.append U'.band) (funext fun i => ?_)) c) t
    show _ = fun t => tangentMap I I (coreMove hτ hi 1) (Fin.append L.band K.band i t)
    induction i using Fin.addCases with
    | left i => exact (Fin.append_left _ _ _).trans (by simp only [Fin.append_left]; rfl)
    | right i => exact (Fin.append_right _ _ _).trans (by simp only [Fin.append_right]; rfl)
  · refine congrArg (SkeinModule.threadEach _ A _) (funext fun c => ?_)
    show Fin.append _ _ (e.symm c) = _
    obtain ⟨c, rfl⟩ := e.surjective c
    rw [Equiv.symm_apply_apply]
    have hx : Fin.append (fun _ : Fin n => (X : Polynomial R))
        (fun _ : Fin L.numComponents => (X : Polynomial R)) = fun _ => X :=
      funext fun i => by induction i using Fin.addCases <;> simp
    refine Eq.trans ?_
        (congrArg (fun f => Fin.append f (fun _ : Fin K.numComponents => T) (e c)) hx)
    exact (congrFun (Fin.append_assoc _ _ _) (e c)).symm

/-- A curve of the torus threaded by `T` next to the core is `T` threaded along that curve beside
the link pushed away. -/
theorem coreUnion_aeval_flatLift [Nontrivial R] (T : Polynomial R)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus) (L : FramedLink I (coreComplement τ)) :
    ∃ hd : Disjoint
        (L.map (contMDiff_coreMove_member hτ hi ho 1) (coreMove_injective hτ hi 1)
          (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv).image
        (γ.flatLift.map (contMDiff_coreShift hτ hi isRadialProfile_tubeProfile)
          (coreShift_injective hτ hi isRadialProfile_tubeProfile)
          (isOrientationPreserving_coreShift hτ hi ho
            isRadialProfile_tubeProfile).injective_mfderiv).image,
      coreUnion hτ hi ho R A
          (aeval (SkeinAlgebra.mk Skein.Torus.orientation R A γ.flatLift) T)
          (SkeinModule.mk _ R A L) =
        SkeinModule.threadBeside (o.restrict (coreComplement τ)) A T _ _ hd := by
  have hd := ((disjoint_range_coreShift_coreMove hτ hi).mono
    (image_subset_range _ γ.flatLift.image) (image_subset_range _ L.image)).symm
  rw [← FramedLink.image_map _ _ _
      (isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv,
    ← FramedLink.image_map _ _ _ (isOrientationPreserving_coreShift hτ hi ho
      isRadialProfile_tubeProfile).injective_mfderiv] at hd
  refine ⟨hd, ?_⟩
  have hT : (aeval (SkeinAlgebra.mk Skein.Torus.orientation R A γ.flatLift) T :
      SkeinAlgebra Skein.Torus.orientation R A) =
      SkeinModule.threadEach (thickeningOrientation Skein.Torus.orientation) A γ.flatLift
        fun _ => T :=
    SkeinModule.isThreading_iff_eq_threadEach.1 (SkeinAlgebra.isThreading_flatLift γ)
  rw [hT, ← SkeinModule.threadEach_X (o := o.restrict (coreComplement τ)) (A := A) L]
  exact (SkeinModule.threadEach_union_map γ.flatLift L (fun _ => T) (fun _ => X) _ _ _ _ _ _
    (disjoint_range_coreShift_coreMove hτ hi) hd.symm).symm.trans
    (SkeinModule.threadBeside_comm T _ _ _)

end SolidTorus

namespace Skein

open SolidTorus (coreComplement coreUnion coreShift coreMove)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation o τ) {A : ℂˣ}
  {X : Type*} [TopologicalSpace X] {y₀ : X} {f : coreComplement τ → X} {N : ℕ}
  {χ : FundamentalGroup X y₀ → ℂ} {φ : SkeinModule (o.restrict (coreComplement τ)) ℂ A →ₗ[ℂ] ℂ}

include ho in
/-- The image of a curve moved by the last move represents what that of the curve did. -/
lemma loopRepresents_coreMove (hf : Continuous f) {γ : ℝ → coreComplement τ} (hc : Continuous γ)
    (hp : Periodic γ 1) {g : FundamentalGroup X y₀} (h : LoopRepresents (f ∘ γ) g) :
    LoopRepresents (f ∘ coreMove hτ hi 1 ∘ γ) g := by
  have h0 : (fun t => f (coreMove hτ hi 0 (γ t))) = f ∘ γ :=
    funext fun t => congrArg f (Subtype.ext (SolidTorus.radialMove_zero _))
  let F : C(ℝ × ℝ, X) := ⟨fun p => f (coreMove hτ hi p.1 (γ p.2)),
    hf.comp ((SolidTorus.contMDiff_coreMove hτ hi ho).continuous.comp
      (continuous_fst.prodMk (hc.comp continuous_snd)))⟩
  exact LoopRepresents.of_homotopy (H := F)
    (fun s t => congrArg (fun x => f (coreMove hτ hi s x)) (hp t)) (by rwa [← h0] at h)

include ho in
/-- A skein of the torus next to the core keeps the shadow of a functional. -/
theorem HasShadowAlong.comp_coreUnion (hf : Continuous f) (h : HasShadowAlong f N χ φ)
    (y : SkeinAlgebra Skein.Torus.orientation ℂ A) :
    HasShadowAlong f N χ (φ ∘ₗ coreUnion hτ hi ho ℂ A y) := by
  intro L K hd hK g hg
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_apply] at ha hb ⊢
    rw [ha, hb, mul_add]
  | hmk r U =>
  obtain ⟨L', K', hd', rfl, hL, hT⟩ :=
    SolidTorus.coreUnion_threadBeside hτ hi ho A (Chebyshev.C ℂ (N : ℤ)) U L K hd
  simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_apply, LinearMap.comp_apply, hT, hL,
    smul_eq_mul]
  rw [h L' _ hd' hK g (loopRepresents_coreMove hτ hi ho hf (K.contMDiff_curve _).continuous
    (K.periodic_curve _) hg)]
  ring

include ho in
/-- The last move keeps the class of a link. -/
lemma mk_map_coreMove (L : FramedLink I (coreComplement τ)) :
    SkeinModule.mk (o.restrict (coreComplement τ)) ℂ A
        (L.map (SolidTorus.contMDiff_coreMove_member hτ hi ho 1)
          (SolidTorus.coreMove_injective hτ hi 1)
          (SolidTorus.isOrientationPreserving_coreMove hτ hi ho 1).injective_mfderiv) =
      SkeinModule.mk _ ℂ A L := by
  have hfam := FramedLink.isSmoothFamily_map L (g := coreMove hτ hi)
    (SolidTorus.contMDiff_coreMove hτ hi ho) (SolidTorus.coreMove_injective hτ hi)
    fun s => (SolidTorus.isOrientationPreserving_coreMove hτ hi ho s).injective_mfderiv
  refine (SkeinModule.mk_eq_mk_of_isIsotopic (o := o.restrict (coreComplement τ)) (R := ℂ) (A := A)
    (.trans L (hfam.member 0) _ (.symm _ _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _)
      fun i => ?_)) hfam.isIsotopic)).symm
  funext t
  show L.band i t = tangentMap I I (coreMove hτ hi 0) (L.band i t)
  rw [show coreMove hτ hi 0 = id from funext fun x => Subtype.ext (SolidTorus.radialMove_zero _),
    tangentMap_id]
  rfl

include ho in
/-- A curve of the torus threaded by `T_N` next to the core multiplies a functional with shadow
`χ` by minus `χ` at the curve. -/
theorem HasShadowAlong.apply_coreUnion_aeval (h : HasShadowAlong f N χ φ)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus) {g : FundamentalGroup X y₀}
    (hg : LoopRepresents (fun t => f (coreShift hτ hi SolidTorus.isRadialProfile_tubeProfile
      (γ t, middleHeight))) g) (x : SkeinModule (o.restrict (coreComplement τ)) ℂ A) :
    φ (coreUnion hτ hi ho ℂ A (aeval (SkeinAlgebra.mk Skein.Torus.orientation ℂ A γ.flatLift)
      (Chebyshev.C ℂ (N : ℤ))) x) = -χ g * φ x := by
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb, mul_add]
  | hmk r L =>
  obtain ⟨hd, e⟩ := SolidTorus.coreUnion_aeval_flatLift hτ hi ho A (Chebyshev.C ℂ (N : ℤ)) γ L
  rw [map_smul, map_smul, map_smul, e, h _ _ hd rfl g hg, mk_map_coreMove hτ hi ho L,
    smul_eq_mul, smul_eq_mul]
  ring

end Skein

end Canon
