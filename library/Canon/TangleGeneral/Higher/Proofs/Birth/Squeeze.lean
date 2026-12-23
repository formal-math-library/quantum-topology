import Canon.TangleGeneral.Higher.Proofs.Birth.FoldTangent
import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze.Intervals
import Canon.TangleGeneral.Higher.Proofs.Cap.Squeeze

/-!
# Squeezing families of tangles onto a fold

In a family of tangles let the fold points lie on the graph of a star profile of the two last
directions.  Then the squeeze
of the profile is regular: the intervals of the last time shrink inside the given ones and those of
the axis move where the fold in the window misses them, the others stay.  So the family is cut down
to the moving boxes, naturally in the profile, keeping its marks and the fold points without rise.
At the end the window is that between the levels at one third and the axis is spanned by the fold
between the points at one sixth.

## Main definitions

* `TangleGeneral.Higher.IsFoldFamily`: the hypothesis on the profile.
* `TangleGeneral.Higher.squeezeFold`: the squeezed family.

## Main results

* `TangleGeneral.Higher.squeezeFold_spatial`, `squeezeFold_zero`: naturality and the start.
* `TangleGeneral.Higher.isMarkedAt_squeezeFold`: classes of marked tangles are kept.
* `TangleGeneral.Higher.mem_squeezeFold_of_deriv_nonpos`: points without rise are kept.
* `TangleGeneral.Higher.foldSet_of_mem_squeezed`: the span of the axis at the end.
-/

open Set HigherBord HigherTangle
open CobordismGeneral.Generation (StarProfile)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (MarkCondition IsMarkedAt Plane markProj simplexMembers)

variable {k n l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- **A family about a fold**: its fold points lie on the graph of the profile over the fold. -/
def IsFoldFamily (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (C : StarProfile (lastTwoIntervals σ.I)) : Prop :=
  ∀ x ∈ σ.M, IsFoldTangent σ.M x →
    x.2.1 (axisDir k n) ∈ C.foldSet x.2.2 ∧
      x.2.1 (Fin.last (k + n)) = C.profile (x.2.1 (axisDir k n), x.2.2)

/-- **Away from the fold the axis is submersive.** -/
theorem isSubmersiveOnAt_cutProj_axisDir (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    {x : Total 0 (k + (n + 1)) l} (hx : x ∈ σ.M) (hfold : ¬ IsFoldTangent σ.M x) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M)
      (cutProj 0 (k + (n + 1)) l (axisDir k n))
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  simp only [IsFoldTangent, not_forall] at hfold
  obtain ⟨v, hv, u, hu, hne⟩ := hfold
  obtain ⟨hxS, c, F, hc, hF, hmaps, honto⟩ := σ.submersion x hx
  refine ⟨hxS, c, F, hc, hF, fun e he ↦ ⟨trivial, hmaps e he⟩, fun w hw ↦ ?_⟩
  obtain ⟨e, he, hew⟩ := honto w.2 hw.2
  set D := v.2 (axisDir k n) * u.2 (Fin.last (k + n)) -
    u.2 (axisDir k n) * v.2 (Fin.last (k + n)) with hD
  have hD0 : D ≠ 0 := sub_ne_zero.2 hne
  let α := w.1 ⟨axisDir k n, le_rfl⟩ - e.2.1 (axisDir k n)
  let β := w.1 ⟨Fin.last (k + n), Fin.le_last _⟩ - e.2.1 (Fin.last (k + n))
  let t := ((α * u.2 (Fin.last (k + n)) - β * u.2 (axisDir k n)) / D) • v +
    ((β * v.2 (axisDir k n) - α * v.2 (Fin.last (k + n))) / D) • u
  have ht : ((t.1, t.2, 0) : Ambient 0 (k + (n + 1)) l) ∈
      tangentSpace (Total.toAmbient '' σ.M) x.toAmbient :=
    show t ∈ verticalSpace σ.M x from
      Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hu)
  rw [tangentSpace_eq_ker hF hxS] at ht
  have hax : t.2 (axisDir k n) = α := by
    simp only [t, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    rw [hD]
    ring
  have hlast : t.2 (Fin.last (k + n)) = β := by
    simp only [t, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    rw [hD]
    ring
  refine ⟨e + (t.1, t.2, 0), ?_, Prod.ext (funext fun j ↦ ?_) ?_⟩
  · rw [map_add, he, show fderiv ℝ F x.toAmbient (t.1, t.2, 0) = 0 from ht, add_zero]
  · obtain ⟨j, hj⟩ := j
    rcases (eq_or_ne j (Fin.last (k + n))) with rfl | hj'
    · simp [cutProj, hlast, β]
    · obtain rfl : j = axisDir k n := le_antisymm (le_axisDir hj') hj
      simp [cutProj, hax, α]
  · have : e.2.2 = w.2 := hew
    simp [cutProj, this]

/-- **The cuts at the squeezed intervals are submersive.** -/
theorem IsFoldFamily.cut_foldIntervals {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {C : StarProfile (lastTwoIntervals σ.I)} (h : IsFoldFamily σ C)
    (hC : IsSmoothProfile C.profile) (hn : 0 < n) (w : Fin (l + 1) → ℝ)
    (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (x : Total 0 (k + (n + 1)) l) (hx : x ∈ σ.M)
    (hbox : x.2 ∈ boxFamily (foldIntervals C hC w))
    (h₁ : (foldIntervals C hC w i).a j x.2.2 ≤ x.2.1 i)
    (h₂ : x.2.1 i ≤ (foldIntervals C hC w i).b j x.2.2) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  by_cases e₁ : i = Fin.last (k + n)
  · subst e₁
    change ((foldIntervals C hC w (lastTwoDir k n 1)).a j x.2.2 ≤ _) at h₁
    change (_ ≤ (foldIntervals C hC w (lastTwoDir k n 1)).b j x.2.2) at h₂
    rw [foldIntervals_lastTwoDir C hC w hn] at h₁ h₂
    obtain ⟨g, g'⟩ :=
      StarProfile.squeezeGrid_levels (C := C) (z := (x.2.2, squeezeInstant w x.2.2)) j
    exact σ.cut_submersive _ j x hx (g.trans h₁) (h₂.trans g')
  by_cases e₀ : i = axisDir k n
  · subst e₀
    refine isSubmersiveOnAt_cutProj_axisDir σ hx fun hfold ↦ ?_
    obtain ⟨hX, hμ⟩ := h x hx hfold
    have hwin := hbox (lastTwoDir k n 1)
    rw [foldIntervals_lastTwoDir C hC w hn] at hwin
    change ((foldIntervals C hC w (lastTwoDir k n 0)).a j x.2.2 ≤ _) at h₁
    change (_ ≤ (foldIntervals C hC w (lastTwoDir k n 0)).b j x.2.2) at h₂
    rw [foldIntervals_lastTwoDir C hC w hn] at h₁ h₂
    exact StarProfile.notMem_Icc_squeezeGrid (C := C)
      (z := (x.2.2, squeezeInstant w x.2.2)) hX (hμ ▸ hwin) j ⟨h₁, h₂⟩
  rw [foldIntervals_of_ne C hC w e₀ e₁] at h₁ h₂
  exact σ.cut_submersive i j x hx h₁ h₂

/-- **At the end of the squeeze the fold covers the span of the axis**, with values inside the
given levels. -/
theorem foldSet_of_mem_squeezed {I₀ : ∀ i, IntSimplex (K i) l}
    (C : StarProfile (lastTwoIntervals I₀)) (hC : IsSmoothProfile C.profile) (hn : 0 < n)
    {s : ExtSimplex l} {X : ℝ}
    (hX : X ∈ Icc ((foldIntervals C hC (fun _ ↦ 1) (axisDir k n)).a 0 s)
      ((foldIntervals C hC (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s)) :
    X ∈ C.foldSet s ∧ C.profile (X, s) ∈
      Ioo ((I₀ (Fin.last (k + n))).a 0 s) ((I₀ (Fin.last (k + n))).b (Fin.last _) s) := by
  change X ∈ Icc ((foldIntervals C hC (fun _ ↦ 1) (lastTwoDir k n 0)).a 0 s)
    ((foldIntervals C hC (fun _ ↦ 1) (lastTwoDir k n 0)).b (Fin.last _) s) at hX
  rw [(foldIntervals_one C hC hn 0 0 s).1, (foldIntervals_one C hC hn 0 (Fin.last _) s).2,
    show C.squeezedGrid.lo 0 0 s = C.spanStart s from if_pos (C.first_zero_last s).1,
    show C.squeezedGrid.hi 0 (Fin.last _) s = C.spanEnd s from if_neg (C.first_zero_last s).2]
    at hX
  have hm := (C.extension_of_mem hX).1
  exact ⟨hm, C.star.subset s hm 1⟩

section Labelled

variable {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l)
  (C : StarProfile (lastTwoIntervals σ.I))
  (h : IsFoldFamily σ.toPBordSimplex C) (hC : IsSmoothProfile C.profile) (hn : 0 < n)
  (w : Fin (l + 1) → ℝ)

/-- **The squeeze**: the family cut down to the moving boxes, the values at the vertices telling
how far. -/
def squeezeFold : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l :=
  σ.cutDown (foldIntervals C hC w) (boxFamily_foldIntervals_subset C hC w hn)
    fun i j x hx hbox ↦ h.cut_foldIntervals hC hn w i j x hx hbox

/-- The points of the squeezed family. -/
theorem mem_squeezeFold_iff {x : Total 0 (k + (n + 1)) l} :
    x ∈ (squeezeFold σ C h hC hn w).M ↔ x ∈ σ.M ∧ x.2 ∈ boxFamily (foldIntervals C hC w) :=
  Iff.rfl

/-- With the values zero nothing changes. -/
theorem squeezeFold_zero : squeezeFold σ C h hC hn (fun _ ↦ 0) = σ := by
  refine LabelledSimplex.ext_label (PBordSimplex.ext (foldIntervals_zero C hC hn) ?_) fun _ _ _ ↦
    rfl
  show σ.M ∩ Prod.snd ⁻¹' boxFamily (foldIntervals C hC fun _ ↦ 0) = σ.M
  rw [foldIntervals_zero C hC hn]
  exact inter_eq_left.2 fun x hx ↦ σ.subset_box x hx

/-- **The squeeze commutes with maps of vertices**, for profiles with the same folds. -/
theorem squeezeFold_spatial (f : Fin (m + 1) → Fin (l + 1))
    (C' : StarProfile (lastTwoIntervals (σ.spatial f).I))
    (h' : IsFoldFamily (σ.spatial f).toPBordSimplex C')
    (hC' : IsSmoothProfile C'.profile)
    (hset : ∀ t, C'.foldSet t = C.foldSet (ExtSimplex.map f t))
    (hprofile : ∀ t, ∀ X ∈ C.foldSet (ExtSimplex.map f t),
      C'.profile (X, t) = C.profile (X, ExtSimplex.map f t)) :
    (squeezeFold σ C h hC hn w).spatial f = squeezeFold (σ.spatial f) C' h' hC' hn (w ∘ f) := by
  have hI : foldIntervals C' hC' (w ∘ f) = fun i ↦ (foldIntervals C hC w i).spatial f :=
    foldIntervals_eq C hC w hn C' hC' f rfl hset hprofile
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI.symm ?_) fun _ _ _ ↦ rfl
  show Total.map f ⁻¹' (σ.M ∩ Prod.snd ⁻¹' boxFamily _) = _ ∩ _
  rw [hI]
  rfl

/-- **It depends on the fold alone.** -/
theorem squeezeFold_congr (C' : StarProfile (lastTwoIntervals σ.I))
    (h' : IsFoldFamily σ.toPBordSimplex C') (hC' : IsSmoothProfile C'.profile)
    (hset : ∀ t, C'.foldSet t = C.foldSet t)
    (hprofile : ∀ t, ∀ X ∈ C.foldSet t, C'.profile (X, t) = C.profile (X, t)) :
    squeezeFold σ C' h' hC' hn w = squeezeFold σ C h hC hn w := by
  have hI : foldIntervals C' hC' w = foldIntervals C hC w := by
    refine (foldIntervals_eq C hC w hn C' hC' id (funext fun i ↦ ?_)
      (fun t ↦ by rw [ExtSimplex.map_id]; exact hset t)
      fun t X hX ↦ by rw [ExtSimplex.map_id] at hX ⊢; exact hprofile t X hX).trans
        (funext fun i ↦ ?_)
    all_goals ext <;> simp [IntSimplex.spatial, ExtSimplex.map_id]
  have key : ∀ J hJ hcut, foldIntervals C hC w = J →
      squeezeFold σ C h hC hn w = σ.cutDown J hJ hcut := by
    rintro _ _ _ rfl
    rfl
  exact (key _ _ _ hI.symm).symm

/-- **The fold points without rise or at the levels of the moving intervals stay.** -/
theorem mem_squeezeFold_of_deriv_nonpos {x : Total 0 (k + (n + 1)) l} (hx : x ∈ σ.M)
    (hX : x.2.1 (axisDir k n) ∈ C.foldSet x.2.2)
    (hμ : x.2.1 (Fin.last (k + n)) = C.profile (x.2.1 (axisDir k n), x.2.2))
    (hd : deriv (fun y ↦ C.profile (y, x.2.2)) (x.2.1 (axisDir k n)) ≤ 0) :
    x ∈ (squeezeFold σ C h hC hn w).M := by
  refine ⟨hx, fun i ↦ ?_⟩
  have hk := StarProfile.squeezeGrid_keep (C := C) (z := (x.2.2, squeezeInstant w x.2.2)) hX
    (Or.inl hd)
  by_cases e₁ : i = Fin.last (k + n)
  · subst e₁
    show x.2.1 (Fin.last (k + n)) ∈ Ioo ((foldIntervals C hC w (lastTwoDir k n 1)).a 0 x.2.2)
      ((foldIntervals C hC w (lastTwoDir k n 1)).b (Fin.last _) x.2.2)
    rw [foldIntervals_lastTwoDir C hC w hn, hμ]
    exact hk 1
  by_cases e₀ : i = axisDir k n
  · subst e₀
    show x.2.1 (axisDir k n) ∈ Ioo ((foldIntervals C hC w (lastTwoDir k n 0)).a 0 x.2.2)
      ((foldIntervals C hC w (lastTwoDir k n 0)).b (Fin.last _) x.2.2)
    rw [foldIntervals_lastTwoDir C hC w hn]
    exact hk 0
  show x.2.1 i ∈ Ioo ((foldIntervals C hC w i).a 0 x.2.2)
    ((foldIntervals C hC w i).b (Fin.last _) x.2.2)
  rw [foldIntervals_of_ne C hC w e₀ e₁]
  exact σ.subset_box x hx i

end Labelled

/-- **The squeeze keeps classes of marked tangles.** -/
theorem isMarkedAt_squeezeFold {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {G : MarkCondition k (n + 1) V}
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l)
    (C : StarProfile (lastTwoIntervals σ.I))
    (h : IsFoldFamily σ.toPBordSimplex C) (hC : IsSmoothProfile C.profile)
    (hn : 0 < n) (w : Fin (l + 1) → ℝ) {s : ExtSimplex l} (hσ : IsMarkedAt G (simplexMembers σ s)) :
    IsMarkedAt G (simplexMembers (squeezeFold σ C h hC hn w) s) :=
  isMarkedAt_cutDown σ _ (boxFamily_foldIntervals_subset C hC w hn)
    (fun i j x hx hbox ↦ h.cut_foldIntervals hC hn w i j x hx hbox) hσ

end TangleGeneral.Higher
