import Canon.Other.Proofs.Lemmas.Manifold.Glue.Assoc
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderDouble

/-!
# Three cylinders

The two ways of making a cylinder three cylinders differ by a shift of the interval, the same on
every fibre and the identity near the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.ClosedOrientedManifold

open Canon.Manifold

variable {d : ℕ} (X : ClosedOrientedManifold d)

/-- A map of manifolds acts on two glued cylinders. -/
def mapDouble {Z : ClosedOrientedManifold d} (f : X.carrier → Z.carrier) :
    X.doubleGluing.Space → Z.doubleGluing.Space :=
  X.doubleGluing.desc (fun a ↦ Z.doubleGluing.inl (f a.1, a.2))
    (fun a ↦ Z.doubleGluing.inr (f a.1, a.2)) fun y ↦ Z.doubleGluing.inl_collar_zero (f y)

theorem mapDouble_seam {Z : ClosedOrientedManifold d} (f : X.carrier → Z.carrier) (y : X.carrier)
    (r : ℝ) : X.mapDouble f (X.doubleGluing.seam (y, r)) = Z.doubleGluing.seam (f y, r) := by
  rcases le_total r 0 with h | h
  · rw [X.doubleGluing.seam_of_nonpos (p := (y, r)) h,
      Z.doubleGluing.seam_of_nonpos (p := (f y, r)) h]; rfl
  · rw [X.doubleGluing.seam_of_nonneg (p := (y, r)) h,
      Z.doubleGluing.seam_of_nonneg (p := (f y, r)) h]; rfl

/-- The double of the cylinder is natural in the manifold. -/
theorem cylinderDouble_map {Z : ClosedOrientedManifold d} (f : X.carrier → Z.carrier)
    (a : X.carrier × Icc (0 : ℝ) 1) :
    Z.cylinderDouble (f a.1, a.2) = X.mapDouble f (X.cylinderDouble a) := by
  have hC := X.doubleGluing.isCylinderGluing_inl rfl
  have hC' := Z.doubleGluing.isCylinderGluing_inl rfl
  have hcoe : ∀ (T : ClosedOrientedManifold d) (b : T.carrier × Icc (0 : ℝ) 1),
      T.cylinderDouble b = absorbMap T.doubleGluing.collar₁ T.doubleGluing.inl
        T.doubleGluing.seam T.doubleGluing.inr b := fun _ _ ↦ rfl
  rw [hcoe, hcoe]
  by_cases h : ∃ p, X.doubleGluing.collar₁ p = a
  · obtain ⟨⟨y, s⟩, rfl⟩ := h
    change absorbMap _ _ _ _ (Z.doubleGluing.collar₁ (f y, s)) = _
    rw [hC'.absorbMap_collar, hC.absorbMap_collar]
    unfold absorbCollar
    split_ifs
    · exact (X.mapDouble_seam f y _).symm
    · rfl
  · have h' : ¬∃ p, Z.doubleGluing.collar₁ p = (f a.1, a.2) := fun ⟨⟨y, s⟩, hp⟩ ↦
      h ⟨(a.1, s), Prod.ext rfl (congrArg Prod.snd hp :)⟩
    rw [absorbMap, absorbMap, Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h]
    rfl

/-- Three cylinders, the first two glued first. -/
abbrev tripleLeft : CollarGluing (𝓡 d) X.carrier X.doubleGluing.Space
    (X.carrier × Icc (0 : ℝ) 1) :=
  (X.idCylinder.comp X.idCylinder).gluing X.idCylinder

/-- Three cylinders, the last two glued first. -/
abbrev tripleRight : CollarGluing (𝓡 d) X.carrier (X.carrier × Icc (0 : ℝ) 1)
    X.doubleGluing.Space :=
  X.idCylinder.gluing (X.idCylinder.comp X.idCylinder)

theorem tripleAssocData :
    CollarGluing.AssocData X.doubleGluing X.doubleGluing X.tripleLeft X.tripleRight :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, X.idCylinder.disjoint_collars⟩

/-- The first of two cylinders doubled. -/
def doubleFirst : X.doubleGluing.Space ≃ₘ^∞⟮collarModel d, collarModel d⟯ X.tripleLeft.Space :=
  CollarGluing.congr (G := X.doubleGluing) (G' := X.tripleLeft) (φ := X.cylinderDouble)
    (ψ := Diffeomorph.refl (collarModel d) (X.carrier × Icc (0 : ℝ) 1) ∞)
    (fun y ↦ (X.eventually_cylinderDouble_top y).mono fun _ h ↦ h)
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl

/-- The second of two cylinders doubled. -/
def doubleSecond : X.doubleGluing.Space ≃ₘ^∞⟮collarModel d, collarModel d⟯ X.tripleRight.Space :=
  CollarGluing.congr (G := X.doubleGluing) (G' := X.tripleRight)
    (φ := Diffeomorph.refl (collarModel d) (X.carrier × Icc (0 : ℝ) 1) ∞) (ψ := X.cylinderDouble)
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    fun y ↦ (X.eventually_cylinderDouble_bot y).mono fun _ h ↦ h

/-- The cylinder made three in one way and one again in the other way. -/
def reassoc : (X.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮collarModel d, collarModel d⟯
    (X.carrier × Icc (0 : ℝ) 1) :=
  (((X.cylinderDouble.trans X.doubleFirst).trans X.tripleAssocData.diffeomorph).trans
    X.doubleSecond.symm).trans X.cylinderDouble.symm

theorem doubleSecond_cylinderDouble_reassoc (a : X.carrier × Icc (0 : ℝ) 1) :
    X.doubleSecond (X.cylinderDouble (X.reassoc a)) =
      X.tripleAssocData.diffeomorph (X.doubleFirst (X.cylinderDouble a)) := by
  simp [reassoc]

/-- Where a point of the cylinder lies in either way of making it three. -/
theorem reassoc_cases (a : X.carrier × Icc (0 : ℝ) 1) :
    (∃ b c, X.cylinderDouble a = X.doubleGluing.inl b ∧
        X.cylinderDouble b = X.doubleGluing.inl c ∧
        X.cylinderDouble (X.reassoc a) = X.doubleGluing.inl c) ∨
    (∃ b c b', X.cylinderDouble a = X.doubleGluing.inl b ∧
        X.cylinderDouble b = X.doubleGluing.inr c ∧
        X.cylinderDouble (X.reassoc a) = X.doubleGluing.inr b' ∧
        X.cylinderDouble b' = X.doubleGluing.inl c) ∨
    ∃ c b', X.cylinderDouble a = X.doubleGluing.inr c ∧
        X.cylinderDouble (X.reassoc a) = X.doubleGluing.inr b' ∧
        X.cylinderDouble b' = X.doubleGluing.inr c := by
  have h := X.doubleSecond_cylinderDouble_reassoc a
  rcases X.doubleGluing.exists_inl_or_inr (X.cylinderDouble a) with ⟨b, hb⟩ | ⟨c, hc⟩
  · rw [← hb] at h
    rcases X.doubleGluing.exists_inl_or_inr (X.cylinderDouble b) with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine .inl ⟨b, c, hb.symm, hc.symm, X.doubleSecond.injective (h.trans ?_)⟩
      change X.tripleAssocData.toRight (X.tripleLeft.inl (X.cylinderDouble b)) = _
      rw [← hc]
      rfl
    · refine .inr (.inl ⟨b, c, X.cylinderDouble.symm (X.doubleGluing.inl c), hb.symm, hc.symm,
        X.doubleSecond.injective (h.trans ?_), X.cylinderDouble.apply_symm_apply _⟩)
      change X.tripleAssocData.toRight (X.tripleLeft.inl (X.cylinderDouble b)) =
        X.tripleRight.inr (X.cylinderDouble (X.cylinderDouble.symm (X.doubleGluing.inl c)))
      rw [← hc, Diffeomorph.apply_symm_apply]
      rfl
  · rw [← hc] at h
    refine .inr (.inr ⟨c, X.cylinderDouble.symm (X.doubleGluing.inr c), hc.symm,
      X.doubleSecond.injective (h.trans ?_), X.cylinderDouble.apply_symm_apply _⟩)
    change X.tripleAssocData.toRight (X.tripleLeft.inr c) =
      X.tripleRight.inr (X.cylinderDouble (X.cylinderDouble.symm (X.doubleGluing.inr c)))
    rw [Diffeomorph.apply_symm_apply]
    rfl

theorem reassoc_map (f : X.carrier → X.carrier) (a : X.carrier × Icc (0 : ℝ) 1) :
    X.reassoc (f a.1, a.2) = (f (X.reassoc a).1, (X.reassoc a).2) := by
  let mL : X.tripleLeft.Space → X.tripleLeft.Space :=
    X.tripleLeft.desc (fun p ↦ X.tripleLeft.inl (X.mapDouble f p))
      (fun b ↦ X.tripleLeft.inr (f b.1, b.2)) fun y ↦ X.tripleLeft.inl_collar_zero (f y)
  let mR : X.tripleRight.Space → X.tripleRight.Space :=
    X.tripleRight.desc (fun b ↦ X.tripleRight.inl (f b.1, b.2))
      (fun p ↦ X.tripleRight.inr (X.mapDouble f p)) fun y ↦ X.tripleRight.inl_collar_zero (f y)
  have h₁ : ∀ q, X.doubleFirst (X.mapDouble f q) = mL (X.doubleFirst q) := fun q ↦ by
    rcases X.doubleGluing.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg X.tripleLeft.inl (X.cylinderDouble_map f b)
    · rfl
  have h₂ : ∀ q, X.doubleSecond (X.mapDouble f q) = mR (X.doubleSecond q) := fun q ↦ by
    rcases X.doubleGluing.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rfl
    · exact congrArg X.tripleRight.inr (X.cylinderDouble_map f b)
  have h₃ : ∀ t, X.tripleAssocData.diffeomorph (mL t) = mR (X.tripleAssocData.diffeomorph t) :=
    fun t ↦ by
      rcases X.tripleLeft.exists_inl_or_inr t with ⟨q, rfl⟩ | ⟨b, rfl⟩
      · rcases X.doubleGluing.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> rfl
      · rfl
  refine X.cylinderDouble.injective (X.doubleSecond.injective ?_)
  change X.doubleSecond (X.cylinderDouble (X.reassoc (f a.1, a.2))) =
    X.doubleSecond (X.cylinderDouble (f (X.reassoc a).1, (X.reassoc a).2))
  rw [doubleSecond_cylinderDouble_reassoc, cylinderDouble_map, h₁, h₃, cylinderDouble_map, h₂,
    doubleSecond_cylinderDouble_reassoc]

theorem eventually_reassoc_bot (x : X.carrier) :
    ∀ᶠ a in 𝓝 (x, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)), X.reassoc a = a := by
  have h := X.eventually_cylinderDouble_bot x
  rw [← cylinderCollarBot_zero x, ← isOpenEmbedding_cylinderCollarBot.map_nhds_eq,
    eventually_map]
  filter_upwards [h] with p hp
  refine X.cylinderDouble.injective (X.doubleSecond.injective
    ((X.doubleSecond_cylinderDouble_reassoc _).trans ?_))
  change _ = X.doubleSecond (X.cylinderDouble _)
  rw [hp]
  change X.tripleAssocData.toRight (X.tripleLeft.inl (X.cylinderDouble _)) = _
  rw [hp]
  rfl

theorem eventually_reassoc_top (x : X.carrier) :
    ∀ᶠ a in 𝓝 (x, (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)), X.reassoc a = a := by
  have h := X.eventually_cylinderDouble_top x
  rw [← cylinderCollarTop_zero x, ← isOpenEmbedding_cylinderCollarTop.map_nhds_eq,
    eventually_map]
  filter_upwards [h] with p hp
  refine X.cylinderDouble.injective (X.doubleSecond.injective
    ((X.doubleSecond_cylinderDouble_reassoc _).trans ?_))
  change _ = X.doubleSecond (X.cylinderDouble _)
  rw [hp]
  change _ = X.tripleRight.inr (X.cylinderDouble _)
  rw [hp]
  rfl

/-! ### Fibrewise diffeomorphisms of the cylinder -/

/-- A map of the interval, extended by the identity. -/
def intervalExtend (h : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc (0 : ℝ) 1 then h ⟨t, ht⟩ else t

theorem intervalExtend_coe (h : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (u : Icc (0 : ℝ) 1) :
    intervalExtend h u = h u :=
  dif_pos u.2

theorem intervalExtend_comp {h k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hk : ∀ u, k (h u) = u) (t : ℝ) :
    intervalExtend k (intervalExtend h t) = t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · simp [intervalExtend, ht, hk]
  · simp [intervalExtend, ht]

theorem intervalExtend_smooth {h : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ h) {m : ℝ} (hm : 0 < m)
    (hfix : ∀ u : Icc (0 : ℝ) 1, (u : ℝ) ≤ m ∨ 1 - m ≤ u → h u = u) :
    ContDiff ℝ ∞ (intervalExtend h) ∧
      ∀ t, t ≤ m ∨ 1 - m ≤ t → intervalExtend h t = t := by
  have hfix' : ∀ t, t ≤ m ∨ 1 - m ≤ t → intervalExtend h t = t := fun t ht ↦ by
    by_cases hI : t ∈ Icc (0 : ℝ) 1
    · simp [intervalExtend, hI, hfix ⟨t, hI⟩ ht]
    · simp [intervalExtend, hI]
  refine ⟨contDiff_iff_contDiffAt.2 fun t ↦ ?_, hfix'⟩
  rcases lt_or_ge t m with ht | ht
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs ↦ hfix' s (.inl hs.le))
  rcases lt_or_ge (1 - m) t with ht' | ht'
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((eventually_gt_nhds ht').mono fun s hs ↦ hfix' s (.inr hs.le))
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have h₁ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s ↦ ((h (projIcc 0 1 zero_le_one s) : Icc (0 : ℝ) 1) : ℝ))
      t :=
    (contMDiff_subtypeVal_Icc.comp hs).contMDiffAt.comp t (contMDiffOn_projIcc.contMDiffAt hI)
  refine (contMDiffAt_iff_contDiffAt.1 h₁).congr_of_eventuallyEq ?_
  filter_upwards [hI] with s hs
  rw [intervalExtend, dif_pos hs, projIcc_of_mem zero_le_one hs]

/-- A diffeomorphism of the cylinder commuting with every self-map of the base and equal to the
identity near the ends is a shift of the interval. -/
theorem exists_shift (Φ : (X.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮collarModel d, collarModel d⟯
      (X.carrier × Icc (0 : ℝ) 1))
    (hmap : ∀ (f : X.carrier → X.carrier) a, Φ (f a.1, a.2) = (f (Φ a).1, (Φ a).2))
    (hbot : ∀ x, ∀ᶠ a in 𝓝 (x, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)), Φ a = a)
    (htop : ∀ x, ∀ᶠ a in 𝓝 (x, (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)), Φ a = a) :
    ∃ g : IntervalShift, ∀ a, Φ a = (a.1, g.onIcc a.2) := by
  rcases isEmpty_or_nonempty X.carrier with hX | ⟨⟨x₀⟩⟩
  · exact ⟨⟨id, 1, contDiff_id, fun t ↦ by simp, one_pos, fun t _ ↦ rfl⟩,
      fun a ↦ hX.elim a.1⟩
  have hfst : ∀ x u, (Φ (x, u)).1 = x := fun x u ↦
    congrArg Prod.fst (hmap (fun _ ↦ x) (x, u))
  have hsnd : ∀ x u, (Φ (x, u)).2 = (Φ (x₀, u)).2 := fun x u ↦
    (congrArg Prod.snd (hmap (fun _ ↦ x) (x₀, u)) :)
  let h : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u ↦ (Φ (x₀, u)).2
  let k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun u ↦ (Φ.symm (x₀, u)).2
  have hsm : ∀ Ψ : (X.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮collarModel d, collarModel d⟯
      (X.carrier × Icc (0 : ℝ) 1), ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ fun u ↦ (Ψ (x₀, u)).2 := fun Ψ ↦
    contMDiff_snd.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hΦ : ∀ u, Φ (x₀, u) = (x₀, h u) := fun u ↦ Prod.ext (hfst _ _) rfl
  have hk : ∀ u, k (h u) = u := fun u ↦ by
    change (Φ.symm (x₀, h u)).2 = u
    rw [← hΦ, Φ.symm_apply_apply]
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ u : Icc (0 : ℝ) 1, (u : ℝ) ≤ m ∨ 1 - m ≤ u → h u = u := by
    have hc : Continuous fun u : Icc (0 : ℝ) 1 ↦ (x₀, u) := by fun_prop
    obtain ⟨ε₀, hε₀, h₀⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto _).eventually (hbot x₀))
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto _).eventually (htop x₀))
    refine ⟨min ε₀ ε₁ / 2, half_pos (lt_min hε₀ hε₁), fun u hu ↦ ?_⟩
    have h₂ := min_le_left ε₀ ε₁
    have h₃ := min_le_right ε₀ ε₁
    rcases hu with hu | hu
    · refine congrArg Prod.snd (h₀ (y := u) ?_)
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg u.2.1]
      linarith
    · refine congrArg Prod.snd (h₁ (y := u) ?_)
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 u.2.2)]
      linarith
  obtain ⟨hg, hgfix⟩ := intervalExtend_smooth (hsm Φ) hm hm'
  obtain ⟨hk', -⟩ := intervalExtend_smooth (hsm Φ.symm) hm fun u hu ↦ by
    have := hk u
    rwa [hm' u hu] at this
  have hne : ∀ t, deriv (intervalExtend h) t ≠ 0 := fun t h0 ↦ by
    have h₁ := ((hk'.differentiable (by simp)) (intervalExtend h t)).hasDerivAt.comp t
      ((hg.differentiable (by simp)) t).hasDerivAt
    have := h₁.unique ((hasDerivAt_id t).congr_of_eventuallyEq
      (Eventually.of_forall (intervalExtend_comp hk)))
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hpos : ∀ t, 0 < deriv (intervalExtend h) t := fun t ↦ by
    have hone : deriv (intervalExtend h) 0 = 1 :=
      ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_lt_nhds hm).mono fun s hs ↦ hgfix s (.inl hs.le))).deriv
    by_contra hle
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0 : ℝ))
      (hg.continuous_deriv (by simp)).continuousOn (show (0 : ℝ) ∈ _ from
        ⟨not_lt.1 hle, zero_le_one.trans_eq hone.symm⟩)
    exact hne s hs
  refine ⟨⟨intervalExtend h, m, hg, hpos, hm, hgfix⟩, fun a ↦ ?_⟩
  refine Prod.ext (hfst a.1 a.2) (Subtype.ext ?_)
  rw [IntervalShift.coe_onIcc]
  exact (congrArg Subtype.val (hsnd a.1 a.2)).trans (intervalExtend_coe h a.2).symm

/-- The two ways of making three cylinders differ by a shift of the interval. -/
theorem exists_reassoc_shift : ∃ g : IntervalShift, ∀ a, X.reassoc a = (a.1, g.onIcc a.2) :=
  X.exists_shift X.reassoc X.reassoc_map X.eventually_reassoc_bot X.eventually_reassoc_top

end Canon.ClosedOrientedManifold
