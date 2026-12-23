import Canon.TangleGeneral.Generation.Proofs.StepLocal.SmoothTrim
import Canon.TangleGeneral.Higher.Proofs.Birth.InnerProfile
import Canon.TangleGeneral.Higher.Proofs.Birth.InnerStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass

/-!
# Cutting down keeps formed stars

A member with the form of a birth keeps it in smaller boxes, and one with the form near the
centred box keeps that when its intervals shrink about their middles; being a star is read at the
middles of the intervals of the last time, so such shrinking keeps it as well.  The squeeze of a
star is again a star, as every level of a squeezed interval is a level of the old one, taken in the
moving box.  So the inner intervals and the squeeze keep the formed stars.

## Main results

* `TangleGeneral.Higher.hasBirthFormNear_simplexMembers_cutDown`: concentric intervals keep forms.
* `TangleGeneral.Higher.isStarMember_simplexMembers_cutDown_iff`: and stars.
* `TangleGeneral.Higher.hasBirthFormNear_innerCut`, `isStarMember_innerCut_iff`: the inner
  intervals.
* `TangleGeneral.Higher.isStarAt_squeezeFold`, `isStarMember_squeezeFold`: the squeeze.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Continuous
open TangleGeneral.Excision (trimLo trimHi)
open TangleGeneral.Labels (LabelledSimplex pathStart labelModel regridLabels)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

section Form

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
  (J : ∀ i, IntSimplex (K i) l) (hJ : boxFamily J ⊆ boxFamily σ.I)
  (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
    x.2.1 i ≤ (J i).b j x.2.2 →
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) (s : ExtSimplex l)

/-- **Smaller boxes keep the form of members.** -/
theorem hasBirthForm_simplexMembers_cutDown (h : HasBirthForm p Q (simplexMembers σ s)) :
    HasBirthForm p Q (simplexMembers (σ.cutDown J hJ hcut) s) :=
  (Generation.simplexMembers_cutDown σ J hJ hcut s).symm ▸ h.regrid _ _

omit hJ hcut in
/-- The form is the form near the centred box. -/
theorem hasBirthFormNear_of_hasBirthForm (h : HasBirthForm p Q (simplexMembers σ s)) :
    HasBirthFormNear p Q (simplexMembers σ s) := by
  refine (hasBirthFormNear_simplexMembers_iff σ s).2 ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
  refine Eq.subst (motive := HasBirthForm p Q) (Eq.symm ?_) h
  refine Eq.trans ?_ ((labelModel (markProj π (Mark k n))).regrid_self
    (isTangFamily_simplexMembers σ) s)
  show regridLabels _ _ _ = regridLabels _ _ _
  congr 1 <;> funext i j <;> simp [trimLo, trimHi]

/-- **Intervals shrunk about their middles keep the form near the centred box.** -/
theorem hasBirthFormNear_simplexMembers_cutDown
    (hlo : ∀ i j, (σ.I i).a j s ≤ (J i).a j s)
    (hmid : ∀ i j, (J i).a j s + (J i).b j s = (σ.I i).a j s + (σ.I i).b j s)
    (h : HasBirthFormNear p Q (simplexMembers σ s)) :
    HasBirthFormNear p Q (simplexMembers (σ.cutDown J hJ hcut) s) := by
  obtain ⟨c, hc, hf⟩ := (hasBirthFormNear_simplexMembers_iff σ s).1 h
  refine (hasBirthFormNear_simplexMembers_iff _ s).2 ⟨c, hc, ?_⟩
  rw [Generation.simplexMembers_cutDown]
  let M := labelModel (markProj π (Mark k n))
  let μ := simplexMembers σ s
  let lo := fun i j ↦ (J i).a j s
  let hi := fun i j ↦ (J i).b j s
  have e₁ : M.regrid (trimLo c lo hi) (trimHi c lo hi) (regridLabels lo hi μ) =
      M.regrid (trimLo c lo hi) (trimHi c lo hi) μ :=
    M.regrid_regrid μ fun i ↦
      ⟨Excision.le_trimLo hc.2 ((J i).lt 0 s).le, Excision.trimHi_le hc.2 ((J i).lt _ s).le⟩
  have e₂ : M.regrid (trimLo c lo hi) (trimHi c lo hi) (M.trimMember c μ) =
      M.regrid (trimLo c lo hi) (trimHi c lo hi) μ :=
    M.regrid_regrid μ fun i ↦ by
      constructor
      · show (1 + c) / 2 * (σ.I i).a 0 s + (1 - c) / 2 * (σ.I i).b 0 s ≤
          (1 + c) / 2 * (J i).a 0 s + (1 - c) / 2 * (J i).b 0 s
        nlinarith [hlo i 0, hmid i 0, hc.1]
      · show (1 - c) / 2 * (J i).a (Fin.last _) s + (1 + c) / 2 * (J i).b (Fin.last _) s ≤
          (1 - c) / 2 * (σ.I i).a (Fin.last _) s + (1 + c) / 2 * (σ.I i).b (Fin.last _) s
        nlinarith [hlo i (Fin.last _), hmid i (Fin.last _), hc.1]
  exact Eq.subst (motive := HasBirthForm p Q) (e₂.trans e₁.symm)
    (hf.regrid (trimLo c lo hi) (trimHi c lo hi))

end Form

section Star

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)
  (J : ∀ i, IntSimplex (K i) l) (hJ : boxFamily J ⊆ boxFamily σ.I)
  (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
    x.2.1 i ≤ (J i).b j x.2.2 →
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient)

/-- **Intervals shrunk about their middles keep and reflect stars.** -/
theorem isStarMember_simplexMembers_cutDown_iff (hn : 1 ≤ n)
    (hlo : ∀ i j s, (σ.I i).a j s ≤ (J i).a j s) (hhi : ∀ i j s, (J i).b j s ≤ (σ.I i).b j s)
    (hmid : ∀ j s, (J (Fin.last (k + n))).a j s + (J (Fin.last (k + n))).b j s =
      (σ.I (Fin.last (k + n))).a j s + (σ.I (Fin.last (k + n))).b j s) (s : ExtSimplex l) :
    IsStarMember (simplexMembers (σ.cutDown J hJ hcut) s) ↔
      IsStarMember (simplexMembers σ s) := by
  set τ := σ.cutDown J hJ hcut
  have hM : τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily J := rfl
  refine forall_congr' fun j ↦ ?_
  have hv : ((simplexMembers σ s).base.lo (Fin.last (k + n)) j +
      (simplexMembers σ s).base.hi (Fin.last (k + n)) j) / 2 =
      ((simplexMembers τ s).base.lo (Fin.last (k + n)) j +
        (simplexMembers τ s).base.hi (Fin.last (k + n)) j) / 2 :=
    congrArg (· / 2) (hmid j s).symm
  rw [hv]
  set v := ((simplexMembers τ s).base.lo (Fin.last (k + n)) j +
    (simplexMembers τ s).base.hi (Fin.last (k + n)) j) / 2
  have h₁ := fun y ↦ mem_memberFoldPoints_centre_iff σ τ.toPBordSimplex hM hlo hhi hn (s := s) j
    (y := y)
  have h₂ := fun y ↦ mem_memberFoldPoints_centre_iff τ τ.toPBordSimplex
    (inter_eq_left.2 fun x hx ↦ τ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    hn (s := s) j (y := y)
  have hpts : memberFoldPoints (simplexMembers τ s) v = memberFoldPoints (simplexMembers σ s) v :=
    Set.ext fun y ↦ (h₂ y).trans (h₁ y).symm
  rw [hpts]
  refine and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ ?_
  obtain ⟨⟨hyτ, -, -⟩, -⟩ := (h₁ y).1 hy
  rw [memberTangents_simplexMembers τ hyτ, memberTangents_simplexMembers σ hyτ.1,
    verticalCoords, verticalCoords,
    show verticalSpace τ.M ((0 : Fin 0 → ℝ), y, s) = _ from verticalSpace_inter_box σ.M J hyτ.2]

end Star

section Cuts

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

/-- The inner ramp shrinks about the middles. -/
theorem innerRamp_add (I : ∀ i, IntSimplex (K i) l) (w : Fin (l + 1) → ℝ)
    (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    (innerRamp I w i).a j s + (innerRamp I w i).b j s = (I i).a j s + (I i).b j s := by
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | h
  · simp only [innerRamp, Function.update_self, trimTimes_a, trimTimes_b]
    ring
  · rw [innerRamp_of_ne I w h]

/-- **The inner intervals keep stars.** -/
theorem isStarMember_innerCut_iff
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)
    (w : Fin (l + 1) → ℝ) (hn : 1 ≤ n) (s : ExtSimplex l) :
    IsStarMember (simplexMembers (innerCut σ w) s) ↔ IsStarMember (simplexMembers σ s) :=
  isStarMember_simplexMembers_cutDown_iff σ _ _ _ hn
    (fun i j s ↦ (innerRamp_mem σ.I w i j s).1) (fun i j s ↦ (innerRamp_mem σ.I w i j s).2)
    (fun j s ↦ innerRamp_add σ.I w _ j s) s

variable {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **The inner intervals keep the form near the centred box.** -/
theorem hasBirthFormNear_innerCut
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
    (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) (h : HasBirthFormNear p Q (simplexMembers σ s)) :
    HasBirthFormNear p Q (simplexMembers (innerCut σ w) s) :=
  hasBirthFormNear_simplexMembers_cutDown σ _ _ _ s (fun i j ↦ (innerRamp_mem σ.I w i j s).1)
    (fun i j ↦ innerRamp_add σ.I w i j s) h

end Cuts

section Squeeze

variable {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {p : Fin (n + 1)}

/-- A point of a family whose axis coordinate and value lie in the moving span is in the moving
box. -/
theorem mem_boxFamily_foldIntervals_of_mem_span {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    (C : StarProfile (lastTwoIntervals σ.I)) (hC : IsSmoothProfile C.profile) (hn : 0 < n)
    (w : Fin (l + 1) → ℝ) {x : Total 0 (k + (n + 1)) l} (hx : x ∈ σ.M)
    (h : ![x.2.1 (axisDir k n), x.2.1 (Fin.last (k + n))] ∈
      C.squeezeGrid.span (x.2.2, squeezeInstant w x.2.2)) :
    x.2 ∈ boxFamily (foldIntervals C hC w) := by
  intro i
  by_cases e₁ : i = Fin.last (k + n)
  · subst e₁
    show x.2.1 (Fin.last (k + n)) ∈ Ioo ((foldIntervals C hC w (lastTwoDir k n 1)).a 0 x.2.2)
      ((foldIntervals C hC w (lastTwoDir k n 1)).b (Fin.last _) x.2.2)
    rw [foldIntervals_lastTwoDir C hC w hn]
    exact h 1
  by_cases e₀ : i = axisDir k n
  · subst e₀
    show x.2.1 (axisDir k n) ∈ Ioo ((foldIntervals C hC w (lastTwoDir k n 0)).a 0 x.2.2)
      ((foldIntervals C hC w (lastTwoDir k n 0)).b (Fin.last _) x.2.2)
    rw [foldIntervals_lastTwoDir C hC w hn]
    exact h 0
  show x.2.1 i ∈ Ioo ((foldIntervals C hC w i).a 0 x.2.2)
    ((foldIntervals C hC w i).b (Fin.last _) x.2.2)
  rw [foldIntervals_of_ne C hC w e₀ e₁]
  exact σ.subset_box x hx i

/-- **The squeeze of a star is a star.** -/
theorem isStarAt_squeezeFold (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l)
    (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (w : Fin (l + 1) → ℝ)
    (hc : HasMemberCharts
      (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w).toPBordSimplex p)
    (s : ExtSimplex l) :
    IsStarAt (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w).toPBordSimplex s := by
  set τ := squeezeFold σ C.toProfile C.isFold C.isSmooth hn w
  have hsub : ∀ {X : ℝ} {y : Fin (k + (n + 1)) → ℝ}, y ∈ foldPoints τ.toPBordSimplex (X, s) →
      X ∈ C.toProfile.foldSet s ∧ foldValue τ.toPBordSimplex (X, s) =
        C.toProfile.profile (X, s) := fun {X y} hy ↦ by
    obtain ⟨hyτ, hf, rfl⟩ := id hy
    have hf' : IsFoldTangent σ.M ((0 : Fin 0 → ℝ), y, s) := by
      simpa only [IsFoldTangent, show τ.M = σ.M ∩ _ from rfl,
        verticalSpace_inter_box σ.M _ hyτ.2] using hf
    obtain ⟨h₁, h₂⟩ := C.isFold _ hyτ.1 hf'
    exact ⟨h₁, (hc.foldValue_eq_last hn hy).trans h₂⟩
  intro j v hv
  set z := (s, squeezeInstant w s)
  have hv' : v ∈ Ioo (C.toProfile.squeezeGrid.lo 1 j z) (C.toProfile.squeezeGrid.hi 1 j z) := by
    have e := foldIntervals_lastTwoDir C.toProfile C.isSmooth w hn 1
    change v ∈ Ioo ((foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 1)).a j s)
      ((foldIntervals C.toProfile C.isSmooth w (lastTwoDir k n 1)).b j s) at hv
    rwa [e] at hv
  obtain ⟨g, g'⟩ := StarProfile.squeezeGrid_levels (C := C.toProfile) (z := z) j
  have hvσ : v ∈ Ioo ((lastTwoIntervals σ.I).lo 1 j s) ((lastTwoIntervals σ.I).hi 1 j s) :=
    ⟨g.trans_lt hv'.1, hv'.2.trans_le g'⟩
  obtain ⟨X, hX, eX⟩ := C.toProfile.star.exists_level s j v hvσ
  obtain ⟨x, hx, rfl, rfl, hf⟩ := C.onFold _ X hX
  obtain ⟨x₀, y, t⟩ := x
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  have hval : y (Fin.last (k + n)) = C.toProfile.profile (y (axisDir k n), t) :=
    (C.isFold _ hx hf).2
  have hbox : (y, t) ∈ boxFamily (foldIntervals C.toProfile C.isSmooth w) := by
    refine mem_boxFamily_foldIntervals_of_mem_span C.toProfile C.isSmooth hn w hx ?_
    show ![y (axisDir k n), y (Fin.last (k + n))] ∈ _
    rw [hval]
    exact StarProfile.squeezeGrid_keep hX (Or.inr ⟨j, eX.symm ▸ hv'⟩)
  have hvert := verticalSpace_inter_box σ.M (foldIntervals C.toProfile C.isSmooth w)
    (x := ((0 : Fin 0 → ℝ), y, t)) hbox
  have hy : y ∈ foldPoints τ.toPBordSimplex (y (axisDir k n), t) :=
    ⟨⟨hx, hbox⟩, by simpa only [IsFoldTangent, show τ.M = σ.M ∩ _ from rfl, hvert] using hf,
      rfl⟩
  refine ⟨⟨y (axisDir k n), ⟨⟨y, hy⟩, (hsub hy).2.trans eX⟩, fun Z ⟨⟨e, he⟩, hZ⟩ ↦ ?_⟩,
    fun Z ⟨e, he⟩ hZ ↦ ?_⟩
  · exact C.toProfile.star.unique t j v hvσ Z (hsub he).1 _ hX
      ((hsub he).2.symm.trans hZ) eX
  · have hev : (fun Y ↦ foldValue τ.toPBordSimplex (Y, t)) =ᶠ[𝓝 Z]
        fun Y ↦ C.toProfile.profile (Y, t) :=
      (((hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left t)).eventually_mem
        (show Z ∈ (fun Y ↦ (Y, t)) ⁻¹' {z | z.1 ∈ foldSet τ.toPBordSimplex z.2} from
          ⟨e, he⟩)).mono fun Y hY ↦ (hsub hY.some_mem).2
    rw [hev.deriv_eq]
    exact C.toProfile.star.rise t j v hvσ Z (hsub he).1 ((hsub he).2.symm.trans hZ)

/-- **So the members of the squeeze are stars.** -/
theorem isStarMember_squeezeFold {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)
    (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (w : Fin (l + 1) → ℝ)
    (hc : HasMemberCharts
      (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w).toPBordSimplex p)
    (s : ExtSimplex l) :
    IsStarMember (simplexMembers (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w) s) :=
  (isStarMember_simplexMembers_iff (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w)
    (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w).toPBordSimplex
    (inter_eq_left.2 fun x hx ↦
      (squeezeFold σ C.toProfile C.isFold C.isSmooth hn w).subset_box x hx).symm
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc s).2
    (isStarAt_squeezeFold σ C hn w hc s)

end Squeeze

end TangleGeneral.Higher
