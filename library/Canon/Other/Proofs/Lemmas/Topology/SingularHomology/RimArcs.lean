import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAttach
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.Compact

/-!
# Arcs on the rim of a disc

Two disjoint compact connected parts of the unit circle of the plane are a deformation retract of
an open subset, and an embedded circle in it is all of it.

## Main results

* `exists_rim_retract_two`.
* `surjective_of_injective_circle_to_sphere`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

/-- The parameter of period one on the unit circle of the plane. -/
def rimHomeomorph : AddCircle (1 : ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype
      (p := (· ∈ Submonoid.unitSphere ℂ)) fun z ↦ by
        simp [Submonoid.unitSphere])

/-- The unit circle less one point is an open interval. -/
theorem exists_interval_isOpenEmbedding (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ (a : ℝ) (k : Ioo a (a + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsOpenEmbedding k ∧ range k = {p}ᶜ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (rimHomeomorph.symm p)
  let Φ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  refine ⟨a, fun x ↦ rimHomeomorph (Φ.toHomeomorphSourceTarget x).1,
    (rimHomeomorph.isOpenEmbedding.comp Φ.open_target.isOpenEmbedding_subtypeVal).comp
      Φ.toHomeomorphSourceTarget.isOpenEmbedding, ?_⟩
  ext q
  constructor
  · rintro ⟨x, rfl⟩ hx
    refine (Φ.toHomeomorphSourceTarget x).2 ?_
    show (Φ.toHomeomorphSourceTarget x).1 = (a : AddCircle (1 : ℝ))
    exact rimHomeomorph.injective (hx.trans (by
      rw [show (a : AddCircle (1 : ℝ)) = rimHomeomorph.symm p from ha,
        Homeomorph.apply_symm_apply]))
  · intro hq
    have ht : rimHomeomorph.symm q ∈ Φ.target := fun h ↦ hq (by
      rw [mem_singleton_iff] at h
      have := congrArg rimHomeomorph h
      rwa [show (a : AddCircle (1 : ℝ)) = rimHomeomorph.symm p from ha,
        Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this)
    exact ⟨Φ.toHomeomorphSourceTarget.symm ⟨_, ht⟩, by
      show rimHomeomorph (Φ.toHomeomorphSourceTarget _).1 = q
      simp⟩

/-- No continuous function on a circle is injective, so an embedded circle in the unit circle of
the plane is all of it. -/
theorem surjective_of_injective_circle_to_sphere
    {f : C(AddCircle (1 : ℝ), Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)} (hf : Injective f) :
    Surjective f := by
  intro p
  by_contra hp
  obtain ⟨a, k, hk, hkr⟩ := exists_interval_isOpenEmbedding p
  have hmem : ∀ x, f x ∈ range k := fun x ↦ hkr ▸ fun h ↦ hp ⟨x, h⟩
  let e := hk.isEmbedding.toHomeomorph
  let g : ℝ → ℝ := fun θ ↦ (e.symm ⟨f θ, hmem _⟩).1
  have hg : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp
    ((f.continuous.comp (AddCircle.continuous_mk' 1)).subtype_mk _))
  have hd : Continuous fun θ ↦ g θ - g (θ + 1 / 2) := hg.sub (hg.comp (by fun_prop))
  have h₁ : g (1 / 2 + 1 / 2) = g 0 := by
    have : ((1 / 2 + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [add_halves, AddCircle.coe_period, AddCircle.coe_zero]
    simp only [g, this]
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ uIcc (0 : ℝ) (1 / 2), g θ - g (θ + 1 / 2) = 0 := by
    refine intermediate_value_uIcc hd.continuousOn ?_
    simp only [zero_add, h₁, mem_uIcc]
    rcases le_total (g 0) (g (1 / 2)) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have h := hf (congrArg Subtype.val
    (e.symm.injective (Subtype.ext (sub_eq_zero.1 hθ))) : f θ = f ↑(θ + 1 / 2))
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1
    (show ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [AddCircle.coe_add] at h
      exact left_eq_add.1 h)
  rw [zsmul_eq_mul, mul_one] at hm
  have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : ((2 : ℝ) * m) = 1)
  omega

/-- The retraction of the line onto an interval, continuously from the identity. -/
def clampHomotopy (u v s x : ℝ) : ℝ := (1 - s) * x + s * max u (min v x)

/-- The retraction stays in an interval around the one retracted to. -/
theorem clampHomotopy_mem {u v s x : ℝ} {O : Set ℝ} (hO : Convex ℝ O) (hx : x ∈ O) (hu : u ∈ O)
    (hv : v ∈ O) (hs : 0 ≤ s) (hs1 : s ≤ 1) : clampHomotopy u v s x ∈ O := by
  refine hO hx ?_ (by linarith) hs (by ring)
  rcases max_choice u (min v x) with h | h <;> rw [h]
  · exact hu
  · rcases min_choice v x with h' | h' <;> rw [h'] <;> assumption

/-- Two disjoint compact connected parts of the circle are a deformation retract of an open set,
with Euler characteristic two. -/
theorem exists_rim_retract_two {J₁ J₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (h₁ : IsCompact J₁) (h₂ : IsCompact J₂) (hc₁ : IsConnected J₁) (hc₂ : IsConnected J₂)
    (hd : Disjoint J₁ J₂) :
    ∃ (N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (H : C(I × N, N)),
      IsOpen N ∧ J₁ ∪ J₂ ⊆ N ∧ (∀ z, H (0, z) = z) ∧
      (∀ z, (H (1, z) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈ J₁ ∪ J₂) ∧
      (∀ s (z : N), (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈ J₁ ∪ J₂ →
        H (s, z) = z) ∧ HasEulerChar ↥(J₁ ∪ J₂) 2 := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ J₁ ∪ J₂ := by
    by_contra h
    push Not at h
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      rimHomeomorph.surjective.connectedSpace rimHomeomorph.continuous
    have hcl : IsClopen J₁ := ⟨h₁.isClosed, by
      rw [← isClosed_compl_iff, show J₁ᶜ = J₂ from Set.ext fun x ↦
        ⟨fun hx ↦ (h x).resolve_left hx, fun hx hx' ↦ Set.disjoint_left.1 hd hx' hx⟩]
      exact h₂.isClosed⟩
    rcases isClopen_iff.1 hcl with h0 | h0
    · exact hc₁.nonempty.ne_empty h0
    · obtain ⟨x, hx⟩ := hc₂.nonempty
      exact Set.disjoint_left.1 hd (h0 ▸ mem_univ x) hx
  obtain ⟨a, k, hk, hkr⟩ := exists_interval_isOpenEmbedding p
  -- each part is an interval of the line
  have hint : ∀ J, IsCompact J → IsConnected J → p ∉ J → ∃ u v : ℝ, u ≤ v ∧
      Icc u v ⊆ Ioo a (a + 1) ∧ ∀ x, k x ∈ J ↔ x.1 ∈ Icc u v := fun J hJ hJc hpJ ↦ by
    have hsub : J ⊆ range k := hkr ▸ subset_compl_singleton_iff.2 hpJ
    have h : IsCompact (Subtype.val '' (k ⁻¹' J)) :=
      (hk.isInducing.isCompact_preimage' hJ hsub).image continuous_subtype_val
    have hcon : IsConnected (Subtype.val '' (k ⁻¹' J)) :=
      (hJc.preimage_of_isOpenMap hk.injective hk.isOpenMap hsub).image _
        continuous_subtype_val.continuousOn
    have hI := eq_Icc_of_connected_compact hcon h
    refine ⟨_, _, nonempty_Icc.1 (hI ▸ hcon.nonempty), ?_, fun x ↦ ?_⟩
    · rw [← hI]
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rw [← hI, Subtype.val_injective.mem_set_image]
      rfl
  obtain ⟨u₁, v₁, hle₁, hO₁, hJ₁⟩ := hint J₁ h₁ hc₁ fun h ↦ hp (Or.inl h)
  obtain ⟨u₂, v₂, hle₂, hO₂, hJ₂⟩ := hint J₂ h₂ hc₂ fun h ↦ hp (Or.inr h)
  wlog hlt : v₁ < u₂ generalizing J₁ J₂ u₁ v₁ u₂ v₂
  · have hlt' : v₂ < u₁ := by
      by_contra hle'
      push Not at hlt hle'
      have hm : max u₁ u₂ ∈ Icc u₁ v₁ ∩ Icc u₂ v₂ :=
        ⟨⟨le_max_left _ _, max_le hle₁ hlt⟩, le_max_right _ _, max_le hle' hle₂⟩
      exact Set.disjoint_left.1 hd ((hJ₁ ⟨_, hO₁ hm.1⟩).2 hm.1) ((hJ₂ ⟨_, hO₁ hm.1⟩).2 hm.2)
    rw [union_comm J₁ J₂] at hp ⊢
    exact this h₂ h₁ hc₂ hc₁ hd.symm hp u₂ v₂ hle₂ hO₂ hJ₂ u₁ v₁ hle₁ hO₁ hJ₁ hlt'
  set m := (v₁ + u₂) / 2 with hm
  set N' : Set (Ioo a (a + 1)) := {x | x.1 ≠ m}
  have hN'o : IsOpen N' := isOpen_ne.preimage continuous_subtype_val
  have hN : ∀ x, k x ∈ J₁ ∪ J₂ → x ∈ N' := fun x hx h ↦ by
    rcases hx with hx | hx
    · have := ((hJ₁ x).1 hx).2; linarith
    · have := ((hJ₂ x).1 hx).1; linarith
  let e : N' ≃ₜ ↥(k '' N') := hk.isEmbedding.homeomorphImage N'
  let r : ℝ → ℝ → ℝ := fun s x ↦ if x < m then clampHomotopy u₁ v₁ s x else clampHomotopy u₂ v₂ s x
  have hr : ∀ (s : I) (x : N'), r s x.1 ∈ Ioo a (a + 1) ∧ r s x.1 ≠ m := fun s x ↦ by
    by_cases hx : (x.1 : ℝ) < m
    · simp only [r, if_pos hx]
      have := clampHomotopy_mem ((convex_Ioo a (a + 1)).inter (convex_Iio m)) ⟨x.1.2, hx⟩
        ⟨hO₁ (left_mem_Icc.2 hle₁), show u₁ < m by linarith⟩
        ⟨hO₁ (right_mem_Icc.2 hle₁), show v₁ < m by linarith⟩ s.2.1 s.2.2
      exact ⟨this.1, this.2.ne⟩
    · have hx' : m < x.1 := lt_of_le_of_ne (not_lt.1 hx) (Ne.symm x.2)
      simp only [r, if_neg hx]
      have := clampHomotopy_mem ((convex_Ioo a (a + 1)).inter (convex_Ioi m)) ⟨x.1.2, hx'⟩
        ⟨hO₂ (left_mem_Icc.2 hle₂), show m < u₂ by linarith⟩
        ⟨hO₂ (right_mem_Icc.2 hle₂), show m < v₂ by linarith⟩ s.2.1 s.2.2
      exact ⟨this.1, this.2.ne'⟩
  have hrc : Continuous fun q : I × N' ↦ r q.1 q.2.1 := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    rcases lt_or_gt_of_ne q.2.2 with h | h
    · refine ContinuousAt.congr (f := fun q : I × N' ↦ clampHomotopy u₁ v₁ q.1 q.2.1)
        (by unfold clampHomotopy; fun_prop) ?_
      filter_upwards [(isOpen_Iio.preimage (by fun_prop :
        Continuous fun q : I × N' ↦ (q.2.1 : ℝ))).mem_nhds h] with q' hq'
      exact (if_pos hq').symm
    · refine ContinuousAt.congr (f := fun q : I × N' ↦ clampHomotopy u₂ v₂ q.1 q.2.1)
        (by unfold clampHomotopy; fun_prop) ?_
      filter_upwards [(isOpen_Ioi.preimage (by fun_prop :
        Continuous fun q : I × N' ↦ (q.2.1 : ℝ))).mem_nhds h] with q' hq'
      exact (if_neg (not_lt.2 (le_of_lt hq'))).symm
  let R : C(I × N', N') := ⟨fun q ↦ ⟨⟨r q.1 q.2.1, (hr q.1 q.2).1⟩, (hr q.1 q.2).2⟩,
    (hrc.subtype_mk _).subtype_mk _⟩
  refine ⟨k '' N', ⟨fun q ↦ e (R (q.1, e.symm q.2)), by fun_prop⟩, hk.isOpenMap _ hN'o,
    fun z hz ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun s z hz ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : z ∈ range k := hkr ▸ fun h ↦ hp (h ▸ hz)
    exact mem_image_of_mem k (hN x hz)
  · obtain ⟨x, rfl⟩ := e.surjective z
    show e (R (0, e.symm (e x))) = e x
    rw [e.symm_apply_apply]
    refine congrArg e (Subtype.ext (Subtype.ext ?_))
    simp [R, r, clampHomotopy]
  · obtain ⟨x, rfl⟩ := e.surjective z
    show k (R (1, e.symm (e x))).1 ∈ J₁ ∪ J₂
    rw [e.symm_apply_apply]
    by_cases hx : (x.1 : ℝ) < m
    · refine Or.inl ((hJ₁ _).2 ?_)
      show r 1 x.1 ∈ Icc u₁ v₁
      simp only [r, if_pos hx, clampHomotopy, sub_self, zero_mul, zero_add, one_mul]
      exact ⟨le_max_left u₁ _, max_le hle₁ (min_le_left _ _)⟩
    · refine Or.inr ((hJ₂ _).2 ?_)
      show r 1 x.1 ∈ Icc u₂ v₂
      simp only [r, if_neg hx, clampHomotopy, sub_self, zero_mul, zero_add, one_mul]
      exact ⟨le_max_left u₂ _, max_le hle₂ (min_le_left _ _)⟩
  · obtain ⟨x, rfl⟩ := e.surjective z
    show e (R (s, e.symm (e x))) = e x
    rw [e.symm_apply_apply]
    refine congrArg e (Subtype.ext (Subtype.ext ?_))
    show r s x.1 = x.1
    rcases hz with hz | hz
    · have h := (hJ₁ x.1).1 hz
      rw [show r s x.1 = clampHomotopy u₁ v₁ s x.1 from if_pos (by linarith [h.2]),
        clampHomotopy, min_eq_right h.2, max_eq_right h.1]
      ring
    · have h := (hJ₂ x.1).1 hz
      rw [show r s x.1 = clampHomotopy u₂ v₂ s x.1 from if_neg (by linarith [h.1]),
        clampHomotopy, min_eq_right h.2, max_eq_right h.1]
      ring
  · have hone : ∀ J : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), p ∉ J → ∀ u v,
      u ≤ v → Icc u v ⊆ Ioo a (a + 1) →
        (∀ x, k x ∈ J ↔ x.1 ∈ Icc u v) → HasEulerChar J 1 := fun J hpJ u v huv hO hJ ↦ by
      have : ContractibleSpace (Icc u v) :=
        (convex_Icc u v).contractibleSpace ⟨u, left_mem_Icc.2 huv⟩
      let f : Icc u v → J := fun x ↦ ⟨k ⟨x, hO x.2⟩, (hJ _).2 x.2⟩
      have he : IsEmbedding f :=
        (hk.isEmbedding.comp (IsEmbedding.inclusion hO)).codRestrict J _
      have hs : range f = univ := eq_univ_of_forall fun ⟨z, hz⟩ ↦ by
        obtain ⟨x, rfl⟩ : z ∈ range k := hkr ▸ fun h ↦ hpJ (h ▸ hz)
        exact ⟨⟨x, (hJ x).1 hz⟩, rfl⟩
      exact (hasEulerChar_of_contractible (X := Icc u v)).of_homeomorph
        (he.toHomeomorph.trans ((Homeomorph.setCongr hs).trans (Homeomorph.Set.univ J)))
    have := HasEulerChar.of_disjoint (X := ↥(J₁ ∪ J₂))
      (U := Subtype.val ⁻¹' J₁) (V := Subtype.val ⁻¹' J₂)
      (by
        convert h₂.isClosed.isOpen_compl.preimage continuous_subtype_val using 1
        ext ⟨z, hz⟩
        exact ⟨fun h h' ↦ Set.disjoint_left.1 hd h h', fun h ↦ hz.resolve_right h⟩)
      (by
        convert h₁.isClosed.isOpen_compl.preimage continuous_subtype_val using 1
        ext ⟨z, hz⟩
        exact ⟨fun h h' ↦ Set.disjoint_left.1 hd h' h, fun h ↦ hz.resolve_left h⟩)
      (by rw [← preimage_union]; exact Subtype.coe_preimage_self _)
      (hd.preimage _)
      ((hone J₁ (fun h ↦ hp (Or.inl h)) u₁ v₁ hle₁ hO₁ hJ₁).of_homeomorph
        (subsetHomeomorph subset_union_left))
      ((hone J₂ (fun h ↦ hp (Or.inr h)) u₂ v₂ hle₂ hO₂ hJ₂).of_homeomorph
        (subsetHomeomorph subset_union_right))
    simpa using this

end Canon

end
