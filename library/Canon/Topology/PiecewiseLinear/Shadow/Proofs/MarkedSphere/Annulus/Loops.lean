/-
Piecewise-affine circles and their covering lines.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Isotopy
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Piecewise-affine loops

A piecewise-affine loop on the unit segment, injective up to its end, makes the line cover the
circle which it runs round.  Lifts exist from vector spaces, are unique on connected sets, and are
piecewise affine where the map is.  A map of a compact set which respects the fibres of a
piecewise-affine projection goes down to a piecewise-affine map.

## Main definitions

* `Canon.MarkedSphere.IsLoopParam`: the loops.
* `Canon.MarkedSphere.loopCover`, `Canon.MarkedSphere.annulusMap`: the line over the circle and
  the strip over the annulus.

## Main results

* `Canon.MarkedSphere.IsLoopParam.exists_lift`, `Canon.MarkedSphere.IsLoopParam.lift_eqOn`.
* `Canon.MarkedSphere.IsLoopParam.isPiecewiseAffineOn_lift`.
* `Canon.MarkedSphere.exists_descend`: maps going down.
-/

noncomputable section

open Set Topology Function

namespace Canon.MarkedSphere

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set E} {γ : ℝ → E}

/-- The loop runs once round the set. -/
structure IsLoopParam (γ : ℝ → E) (S : Set E) : Prop where
  /-- It is piecewise affine. -/
  pl : IsPiecewiseAffineOn γ (Icc 0 1)
  /-- It meets itself only at its end. -/
  injOn : InjOn γ (Ico 0 1)
  /-- It is closed. -/
  closed : γ 0 = γ 1
  /-- It fills the set. -/
  image : γ '' Icc 0 1 = S

/-- The line over the circle. -/
def loopCover (γ : ℝ → E) (s : ℝ) : E :=
  γ (Int.fract s)

/-- The strip over the annulus. -/
def annulusMap (γ : ℝ → E) (z : ℝ × ℝ) : E × ℝ :=
  (loopCover γ z.1, z.2)

namespace IsLoopParam

variable (h : IsLoopParam γ S)
include h

/-- On the unit segment the line over the circle is the loop. -/
theorem loopCover_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : loopCover γ s = γ s := by
  rcases hs.2.lt_or_eq with h1 | rfl
  · rw [loopCover, Int.fract_eq_self.2 ⟨hs.1, h1⟩]
  · rw [loopCover, Int.fract_one, h.closed]

omit h [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Whole turns do not matter. -/
theorem loopCover_add_int (γ : ℝ → E) (s : ℝ) (k : ℤ) : loopCover γ (s + k) = loopCover γ s := by
  rw [loopCover, loopCover, Int.fract_add_intCast]

/-- Two points lie over one point when they differ by whole turns. -/
theorem loopCover_eq_iff {s t : ℝ} : loopCover γ s = loopCover γ t ↔ ∃ k : ℤ, s = t + k := by
  refine ⟨fun he ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ loopCover_add_int γ t k⟩
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1
    (h.injOn ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ he)
  exact ⟨k, by linarith⟩

/-- The line lies over the circle. -/
theorem loopCover_mem (s : ℝ) : loopCover γ s ∈ S :=
  h.image ▸ mem_image_of_mem γ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

/-- The circle is compact. -/
theorem isCompact : IsCompact S :=
  h.image ▸ isCompact_Icc.image_of_continuousOn h.pl.1

/-- The line over the circle is the continuous map of the circle composed with the quotient. -/
theorem exists_homeomorph : ∃ e : AddCircle (1 : ℝ) ≃ₜ S,
    ∀ s : ℝ, (e (s : AddCircle (1 : ℝ)) : E) = loopCover γ s := by
  have hc : Continuous (AddCircle.liftIco (1 : ℝ) 0 γ) :=
    AddCircle.liftIco_continuous (by rw [zero_add]; exact h.closed)
      (by rw [zero_add]; exact h.pl.1)
  have hval : ∀ s : ℝ, AddCircle.liftIco (1 : ℝ) 0 γ (s : AddCircle (1 : ℝ)) = loopCover γ s := by
    intro s
    have hs : (s : AddCircle (1 : ℝ)) = ((Int.fract s : ℝ) : AddCircle (1 : ℝ)) := by
      refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊s⌋, ?_⟩)
      rw [Int.fract, zsmul_one]
      push_cast
      ring
    rw [hs, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩]
    rfl
  have hmem : ∀ x, AddCircle.liftIco (1 : ℝ) 0 γ x ∈ S := fun x ↦ by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hval s).symm ▸ h.loopCover_mem s
  let f : AddCircle (1 : ℝ) → S := fun x ↦ ⟨_, hmem x⟩
  have hinj : Injective f := fun x y he ↦ by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have he' : loopCover γ s = loopCover γ t := by
      rw [← hval, ← hval]
      exact congrArg Subtype.val he
    obtain ⟨k, rfl⟩ := h.loopCover_eq_iff.1 he'
    simp
  have hsurj : Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨s, hs, rfl⟩ := h.image.ge hy
    exact ⟨(s : AddCircle (1 : ℝ)), Subtype.ext ((hval s).trans (h.loopCover_eq hs))⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
    (hc.subtype_mk _), hval⟩

/-- The line over the circle is continuous. -/
theorem continuous_loopCover : Continuous (loopCover γ) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  exact (continuous_subtype_val.comp (e.continuous.comp continuous_quotient_mk')).congr he

/-- The line covers the circle. -/
theorem isCoveringMap : IsCoveringMap fun s ↦ (⟨loopCover γ s, h.loopCover_mem s⟩ : S) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  have := (AddCircle.isCoveringMap_coe (1 : ℝ)).homeomorph_comp e
  exact (funext fun s ↦ Subtype.ext (he s) :
    e ∘ (fun s : ℝ ↦ (s : AddCircle (1 : ℝ))) = fun s ↦ ⟨_, h.loopCover_mem s⟩) ▸ this

/-- A map of a vector space to the circle lifts to the line. -/
theorem exists_lift {v : V → E} (hv : Continuous v) (hvS : ∀ z, v z ∈ S) {z₀ : V} {s₀ : ℝ}
    (h₀ : loopCover γ s₀ = v z₀) :
    ∃ f : V → ℝ, Continuous f ∧ f z₀ = s₀ ∧ ∀ z, loopCover γ (f z) = v z := by
  obtain ⟨f, ⟨hf₀, hf⟩, -⟩ := h.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun z ↦ (⟨v z, hvS z⟩ : S), hv.subtype_mk _⟩ z₀ s₀ (Subtype.ext h₀)
  exact ⟨f, f.continuous, hf₀, fun z ↦ congrArg Subtype.val (congrFun hf z)⟩

/-- Lifts on a connected set which agree at one point agree. -/
theorem lift_eqOn {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsPreconnected D)
    {f g : X → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (he : ∀ z ∈ D, loopCover γ (f z) = loopCover γ (g z)) {z₀ : X} (hz₀ : z₀ ∈ D)
    (h₀ : f z₀ = g z₀) : EqOn f g D :=
  h.isCoveringMap.eqOn_of_comp_eqOn hD hf hg (fun z hz ↦ Subtype.ext (he z hz)) hz₀ h₀

/-- Finitely many affine sections, up to whole turns. -/
theorem exists_sections [FiniteDimensional ℝ E] : ∃ Sec : Set (E →ᴬ[ℝ] ℝ), Sec.Finite ∧
    ∀ s : ℝ, ∃ a ∈ Sec, ∃ k : ℤ, s = k + a (loopCover γ s) := by
  have key : ∀ a b : ℝ, Icc a b ⊆ Icc 0 1 → InjOn γ (Icc a b) →
      ∃ Sec : Set (E →ᴬ[ℝ] ℝ), Sec.Finite ∧ ∀ s ∈ Icc a b, ∃ g ∈ Sec, s = g (γ s) := by
    intro a b hab hinj
    obtain ⟨g, hg, hinv⟩ := (IsConvexUnion.of_convex (convex_Icc a b) isCompact_Icc).exists_inverse
      (F := E) ⟨h.pl.mono hab, hinj.bijOn_image⟩
    obtain ⟨A, hA, hAg⟩ := hg.isPiecewiseAffineOn.exists_finite_selection
      (isCompact_Icc.image_of_continuousOn (h.pl.1.mono hab))
    refine ⟨A, hA, fun s hs ↦ ?_⟩
    obtain ⟨c, hc, hcs⟩ := hAg (γ s) (mem_image_of_mem γ hs)
    exact ⟨c, hc, by rw [← hcs, hinv.1 hs]⟩
  obtain ⟨A, hA, hAs⟩ := key 0 (1 / 2) (Icc_subset_Icc_right (by norm_num))
    (h.injOn.mono (Icc_subset_Ico_right (by norm_num)))
  have hinj' : InjOn γ (Icc (1 / 2) 1) := by
    intro x hx y hy he
    have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    rcases hx.2.lt_or_eq with hx1 | rfl <;> rcases hy.2.lt_or_eq with hy1 | rfl
    · exact h.injOn ⟨by linarith [hx.1], hx1⟩ ⟨by linarith [hy.1], hy1⟩ he
    · linarith [h.injOn ⟨by linarith [hx.1], hx1⟩ h01 (he.trans h.closed.symm), hx.1]
    · linarith [h.injOn h01 ⟨by linarith [hy.1], hy1⟩ (h.closed.trans he), hy.1]
    · rfl
  obtain ⟨B, hB, hBs⟩ := key (1 / 2) 1 (Icc_subset_Icc_left (by norm_num)) hinj'
  refine ⟨A ∪ B, hA.union hB, fun s ↦ ?_⟩
  have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rcases le_total (Int.fract s) (1 / 2) with h' | h'
  · obtain ⟨a, ha, has⟩ := hAs _ ⟨hs.1, h'⟩
    exact ⟨a, Or.inl ha, ⌊s⌋, by rw [loopCover, ← has, Int.floor_add_fract]⟩
  · obtain ⟨a, ha, has⟩ := hBs _ ⟨h', hs.2⟩
    exact ⟨a, Or.inr ha, ⌊s⌋, by rw [loopCover, ← has, Int.floor_add_fract]⟩

/-- The line over the circle is piecewise affine on compact sets. -/
theorem isPiecewiseAffineOn_loopCover {D : Set ℝ} (hD : IsCompact D) :
    IsPiecewiseAffineOn (loopCover γ) D := by
  obtain ⟨A, hA, hAγ⟩ := h.pl.exists_finite_selection isCompact_Icc
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn continuousOn_id
  let shift : ℤ → (ℝ →ᴬ[ℝ] ℝ) := fun k ↦
    ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (-(k : ℝ))
  refine isPiecewiseAffineOn_of_selection h.continuous_loopCover.continuousOn
    (image2 (fun (g : ℝ →ᴬ[ℝ] E) (k : ℤ) ↦ g.comp (shift k)) A (Icc ⌊-C⌋ ⌊C⌋))
    (hA.image2 _ (finite_Icc _ _)) fun s hs ↦ ?_
  obtain ⟨g, hg, hgs⟩ := hAγ _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hs' := abs_le.1 (Real.norm_eq_abs s ▸ hC s hs)
  refine ⟨_, mem_image2_of_mem hg ⟨Int.floor_le_floor hs'.1, Int.floor_le_floor hs'.2⟩, ?_⟩
  simp only [loopCover, hgs, shift, ContinuousAffineMap.coe_comp, comp_apply]
  congr 1

/-- A lift of a piecewise-affine map is piecewise affine. -/
theorem isPiecewiseAffineOn_lift [FiniteDimensional ℝ E] {D : Set V} (hD : IsCompact D)
    {f : V → ℝ} (hf : ContinuousOn f D) {v : V → E} (hv : IsPiecewiseAffineOn v D)
    (hfv : ∀ z ∈ D, loopCover γ (f z) = v z) : IsPiecewiseAffineOn f D := by
  obtain ⟨Sec, hSec, hsec⟩ := h.exists_sections
  obtain ⟨B, hB, hBv⟩ := hv.exists_finite_selection hD
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hf
  obtain ⟨C', hC'⟩ : ∃ C', ∀ a ∈ Sec, ∀ y ∈ S, ‖a y‖ ≤ C' := by
    choose M hM using fun a : E →ᴬ[ℝ] ℝ ↦
      h.isCompact.exists_bound_of_continuousOn a.continuous.continuousOn
    obtain ⟨C', hC'⟩ := (hSec.image M).bddAbove
    exact ⟨C', fun a ha y hy ↦ (hM a y hy).trans (hC' (mem_image_of_mem M ha))⟩
  refine isPiecewiseAffineOn_of_selection hf
    (image2 (fun (k : ℤ) (c : V →ᴬ[ℝ] ℝ) ↦ ContinuousAffineMap.const ℝ V (k : ℝ) + c)
      (Icc (-⌈C + C'⌉) ⌈C + C'⌉) (image2 (fun a b ↦ a.comp b) Sec B))
    ((finite_Icc _ _).image2 _ (hSec.image2 _ hB)) fun z hz ↦ ?_
  obtain ⟨a, ha, k, hk⟩ := hsec (f z)
  obtain ⟨b, hb, hbz⟩ := hBv z hz
  rw [hfv z hz, hbz] at hk
  have h1 := abs_le.1 (Real.norm_eq_abs (f z) ▸ hC z hz)
  have h2 := abs_le.1 (Real.norm_eq_abs _ ▸ hC' a ha (b z)
    (by rw [← hbz, ← hfv z hz]; exact h.loopCover_mem _))
  have hkR : |(k : ℝ)| ≤ C + C' := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨_, mem_image2_of_mem (a := k) ?_ (mem_image2_of_mem ha hb), by simpa using hk⟩
  have := hkR.trans (Int.le_ceil _)
  rw [← Int.cast_abs, Int.cast_le, abs_le] at this
  exact this

/-- The strip goes to the annulus continuously. -/
theorem continuous_annulusMap : Continuous (annulusMap γ) :=
  (h.continuous_loopCover.comp continuous_fst).prodMk continuous_snd

/-- The strip goes to the annulus piecewise affinely on compact sets. -/
theorem isPiecewiseAffineOn_annulusMap {D : Set (ℝ × ℝ)} (hD : IsCompact D) :
    IsPiecewiseAffineOn (annulusMap γ) D :=
  ((h.isPiecewiseAffineOn_loopCover (hD.image continuous_fst)).comp
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap D)
    fun _ hz ↦ mem_image_of_mem _ hz).prodMk
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap D)

end IsLoopParam

/-- A map of a compact set which respects the fibres of a projection with finitely many affine
sections goes down to a piecewise-affine map. -/
theorem exists_descend {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {X : Set V}
    {Y : Set F} {p : V → F} (hX : IsCompact X)
    (hp : IsPiecewiseAffineOn p X) (hpX : p '' X = Y) {Sec : Set (F →ᴬ[ℝ] V)} (hSec : Sec.Finite)
    (hsec : ∀ x ∈ X, ∃ a ∈ Sec, a (p x) = x) {g : V → G} (hg : IsPiecewiseAffineOn g X)
    (hfib : ∀ x ∈ X, ∀ x' ∈ X, p x = p x' → g x = g x') :
    ∃ g' : F → G, IsPiecewiseAffineOn g' Y ∧ ∀ x ∈ X, g' (p x) = g x := by
  classical
  have hg' : ∀ x ∈ X, g (invFunOn p X (p x)) = g x := fun x hx ↦
    hfib _ (invFunOn_mem ⟨x, hx, rfl⟩) x hx (invFunOn_eq ⟨x, hx, rfl⟩)
  refine ⟨g ∘ invFunOn p X, ?_, hg'⟩
  obtain ⟨B, hB, hBg⟩ := hg.exists_finite_selection hX
  refine isPiecewiseAffineOn_of_selection ?_ (image2 (fun b a ↦ b.comp a) B Sec)
    (hB.image2 _ hSec) fun y hy ↦ ?_
  · refine continuousOn_iff_isClosed.2 fun t ht ↦ ?_
    refine ⟨p '' (X ∩ g ⁻¹' t), ?_, ?_⟩
    · exact ((hX.of_isClosed_subset (hg.1.preimage_isClosed_of_isClosed hX.isClosed ht)
        inter_subset_left).image_of_continuousOn (hp.1.mono inter_subset_left)).isClosed
    · ext y
      refine ⟨fun ⟨hy1, hy2⟩ ↦ ⟨?_, hy2⟩, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hpX.ge hy2
        exact ⟨x, ⟨hx, by rw [mem_preimage, comp_apply, hg' x hx] at hy1; exact hy1⟩, rfl⟩
      · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hy2⟩
        refine ⟨?_, hy2⟩
        rw [mem_preimage, comp_apply, hg' x hx]
        exact hxt
  · obtain ⟨x, hx, rfl⟩ := hpX.ge hy
    obtain ⟨a, ha, hax⟩ := hsec x hx
    obtain ⟨b, hb, hbx⟩ := hBg x hx
    exact ⟨_, mem_image2_of_mem hb ha, by rw [comp_apply, hg' x hx, ContinuousAffineMap.coe_comp,
      comp_apply, hax, hbx]⟩

end Canon.MarkedSphere
