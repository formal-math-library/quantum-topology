import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBox
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent

/-!
# The box of a modification seen in space

A box that misses the new cores and the point at infinity of a surgery is, near itself, the image
of a positive chart of space off the link, and a class that agrees with another one outside the
box gives the link the same degrees.

## Main results

* `Canon.ColouredTriple.exists_spaceChart_modificationBox`
* `Canon.ColouredTriple.IsReadBy.degree_eq_of_agreesOutside`
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A neighbourhood of the box receives space, by a map that rests near the box. -/
private lemma exists_boxSqueezed {W : Set E3} (hW : IsOpen W) (hsub : modificationBox ⊆ W) :
    ∃ s : E3 → E3, ContDiff ℝ ∞ s ∧ Injective s ∧ (∀ p, s p ∈ W) ∧
      (∀ q, 0 < Matrix.det (Matrix.of fun i j => fderiv ℝ s q (EuclideanSpace.single j 1) i)) ∧
      ∀ x ∈ modificationBox, s =ᶠ[𝓝 x] _root_.id := by
  have hmb : ∀ x : E3, x ∈ modificationBox ↔
      x 0 ∈ Icc (0 : ℝ) 3 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 ∈ Icc (0 : ℝ) 2 := fun x => Iff.rfl
  let mid : Fin 3 → ℝ := ![3 / 2, 0, 1]
  let half : Fin 3 → ℝ := ![3 / 2, 1, 1]
  have hbox : ∀ x : E3, x ∈ modificationBox ↔ ∀ i, |x i - mid i| ≤ half i := fun x => by
    simp only [hmb, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, mid, half, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      abs_le, mem_Icc]
    constructor
    · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hcont : ∀ x : E3, ∀ i, Continuous fun η : ℝ => mid i + η * (x i - mid i) := fun x i => by
    fun_prop
  -- some dilate of the box still lies in the neighbourhood
  obtain ⟨η, hη, hin⟩ : ∃ η > (0 : ℝ), ∀ p : E3, (∀ i, |p i - mid i| ≤ half i + η) → p ∈ W := by
    have hcpt : IsCompact modificationBox := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · rw [show modificationBox = ⋂ i, {x : E3 | |x i - mid i| ≤ half i} by ext x; simp [hbox]]
        exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
      · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 5)).subset fun x hx => ?_
        obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := (hmb x).1 hx
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        nlinarith
    obtain ⟨δ, hδ, hball⟩ := hcpt.exists_thickening_subset_open hW hsub
    refine ⟨δ / 4, by linarith, fun p hp => hball (Metric.mem_thickening_iff.2
      ⟨WithLp.toLp 2 fun i => max (mid i - half i) (min (mid i + half i) (p i)), ?_, ?_⟩)⟩
    · refine (hbox _).2 fun i => ?_
      have hh : 0 ≤ half i := by fin_cases i <;> norm_num [half]
      rw [abs_le]
      simp only
      constructor
      · linarith [le_max_left (mid i - half i) (min (mid i + half i) (p i))]
      · linarith [max_le (show mid i - half i ≤ mid i + half i by linarith)
          (min_le_left (mid i + half i) (p i))]
    · have key : ∀ i,
          |p i - max (mid i - half i) (min (mid i + half i) (p i))| ≤ δ / 4 := fun i => by
        have hh : 0 ≤ half i := by fin_cases i <;> norm_num [half]
        obtain ⟨l, u⟩ := abs_le.1 (hp i)
        rw [abs_le]
        rcases le_total (mid i + half i) (p i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; constructor <;> linarith
        · rw [min_eq_right h]
          rcases le_total (mid i - half i) (p i) with h' | h'
          · rw [max_eq_right h']; constructor <;> linarith
          · rw [max_eq_left h']; constructor <;> linarith
      rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
      simp only [Real.dist_eq, sq_abs]
      nlinarith [abs_le.1 (key 0), abs_le.1 (key 1), abs_le.1 (key 2)]
  choose f hf hd hmem hfix using fun i => YGraphModel.exists_lineSqueeze (mid i)
    (b := half i + η / 2) (B := half i + η) (by fin_cases i <;> simp [half] <;> linarith)
    (by linarith)
  choose d hd0 hd1 using hd
  refine ⟨fun p => WithLp.toLp 2 fun i => f i (p i), contDiff_euclidean.2 fun i =>
    (hf i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff, fun p q h => ?_,
    fun p => hin _ fun i => (abs_sub_lt_iff.2 ⟨by linarith [(hmem i (p i)).2],
      by linarith [(hmem i (p i)).1]⟩).le, fun q => ?_, fun x hx => ?_⟩
  · ext i
    exact (strictMono_of_deriv_pos fun t => by rw [(hd1 i t).deriv]; exact hd0 i t).injective
      (congrArg (fun z : E3 => z i) h)
  · have hD : Differentiable ℝ fun p : E3 => (WithLp.toLp 2 fun i => f i (p i) : E3) :=
      (contDiff_euclidean.2 fun i => (hf i).comp
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).differentiable (by simp)
    have hentry : ∀ (w : E3) i,
        fderiv ℝ (fun p : E3 => (WithLp.toLp 2 fun i => f i (p i) : E3)) q w i =
          d i (q i) * w i := fun w i => by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q (hD q).hasFDerivAt).unique
        ((hd1 i (q i)).comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)
      simpa using DFunLike.congr_fun h1 w
    simp [hentry, Matrix.det_fin_three, hd0]
  · have hev : ∀ᶠ y in 𝓝 x, ∀ i, |y i - mid i| < half i + η / 2 := by
      refine eventually_all.2 fun i =>
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      linarith [(hbox x).1 hx i]
    filter_upwards [hev] with y hy
    ext i
    exact hfix i (y i) (hy i).le

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}

/-- **The box in space.** A box that misses the new cores and the point at infinity is, near
itself, the image of a positive chart of space off the link. -/
theorem exists_spaceChart_modificationBox
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) {φ : E3 → X.manifold.carrier}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (hor : IsOrientationPreserving (standardOrientation 3) X.manifold.orientation φ)
    (hcore : ∀ i t, σ i (t, 0) ∉ φ '' modificationBox)
    (hpole : ψ SphereThree.northPole ∉ φ '' modificationBox) :
    ∃ Φ : E3 → E3, IsPositiveEmbedding (standardOrientation 3) Φ ∧ (∀ p, Φ p ∉ L.toLink.image) ∧
      ∀ x ∈ modificationBox, (ψ ∘ toSphereThree) ∘ Φ =ᶠ[𝓝 x] φ := by
  have hV : IsOpen L.toLink.imageᶜ := L.toLink.isCompact_image.isClosed.isOpen_compl
  set F := ψ ∘ toSphereThree
  have hF : IsOpen (F '' L.toLink.imageᶜ) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    have hl := hg.isLocalDiffeomorphAt_comp_toSphereThree hx
    refine mem_of_superset (Filter.inter_mem
      (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)
      (hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hV.mem_nhds
        (show hl.localInverse (F x) ∈ L.toLink.imageᶜ by
          rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hx)))) ?_
    exact fun y hy => ⟨_, hy.2, hl.localInverse_right_inv hy.1⟩
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).contMDiffAt.continuousAt
  obtain ⟨s, hs, hsi, hsW, hsdet, hsid⟩ :=
    exists_boxSqueezed (hF.preimage hφc) fun x hx => by
      rcases hg.cover (φ x) with ⟨q, hq, e⟩ | ⟨i, t, e⟩
      · have hn : q ≠ SphereThree.northPole := fun h => hpole ⟨x, hx, h ▸ e.symm⟩
        exact ⟨ofSphereThree q, fun h => hq ⟨_, h, toSphereThree_ofSphereThree hn⟩,
          (congrArg ψ (toSphereThree_ofSphereThree hn)).trans e⟩
      · exact (hcore i t ⟨x, hx, e.symm⟩).elim
  have hφp : IsPositiveEmbedding X.manifold.orientation φ :=
    isPositiveEmbedding_of_isOrientationPreserving (fun x => (hφ x).contMDiffAt) hinj hor
  have hφ₁ := hφp.comp_of_det_pos hs hsi hsdet
  choose Φ hΦV hΦ using hsW
  have hFi := hg.injOn_comp_toSphereThree
  have hΦs : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ := fun p => by
    have hl := hg.isLocalDiffeomorphAt_comp_toSphereThree (hΦV p)
    have hg₁ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (hl.localInverse ∘ (φ ∘ s)) p :=
      (show ContMDiffAt (𝓡 3) (𝓡 3) ∞ hl.localInverse ((φ ∘ s) p) by
        rw [show (φ ∘ s) p = F (Φ p) from (hΦ p).symm]
        exact hl.localInverse_contMDiffAt).comp p hφ₁.2.1.contMDiffAt
    refine hg₁.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 ((φ ∘ s) p), y ∈ hl.localInverse.source ∧
        hl.localInverse y ∈ L.toLink.imageᶜ := by
      rw [show (φ ∘ s) p = F (Φ p) from (hΦ p).symm]
      exact (hl.localInverse.open_source.eventually_mem hl.localInverse_mem_source).and
        (hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hV.mem_nhds
          (show hl.localInverse (F (Φ p)) ∈ L.toLink.imageᶜ by
            rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hΦV p)))
    filter_upwards [hφ₁.2.1.continuous.continuousAt.eventually h1] with q hq
    exact hFi (hΦV q) hq.2 ((hΦ q).trans (hl.localInverse_right_inv hq.1).symm)
  refine ⟨Φ, isPositiveEmbedding_of_isOrientationPreserving hΦs
    (fun p q h => hsi (hinj ((hΦ p).symm.trans ((congrArg F h).trans (hΦ q))))) fun p => ?_,
    fun p => hΦV p, fun x hx => ?_⟩
  · refine PreservesOrientationAt.of_comp_left (hg.preservesOrientationAt (hΦV p)) ?_
      ((hg.isLocalDiffeomorphAt_comp_toSphereThree (hΦV p)).mdifferentiableAt (by simp))
      (hΦs.mdifferentiableAt (by simp))
    rw [show F ∘ Φ = φ ∘ s from funext hΦ]
    exact hφ₁.isOrientationPreserving p
  · filter_upwards [hsid x hx] with y hy
    exact (hΦ y).trans (congrArg φ hy)

/-- **Degrees outside a box.** A class that agrees with that of the triple outside `B` gives the
link the same degrees, if `B` comes from a closed set off the link. -/
theorem IsReadBy.degree_eq_of_agreesOutside {G₀ G₁ : SpaceRibbonGraph r}
    {g g₁ : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (h₀ : X.IsReadBy L ψ G₀ g)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} {hG : G.numEnds = 0}
    {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h₁ : IsReadBy ⟨X.manifold, G, hG, ω'⟩ L ψ G₁ g₁) {B : Set X.manifold.carrier}
    (hA : X.AgreesOutside G ω' B) {C : Set E3} (hC : IsClosed C)
    (hdC : Disjoint L.toLink.image C) (hCB : (ψ ∘ toSphereThree) '' C = B)
    (hsub : G.image ⊆ X.graph.image ∪ B) : g₁ = g := funext fun i => by
  obtain ⟨j, j', hj, hj', hjω⟩ := hA
  obtain ⟨γ, hγ⟩ := hg.tubes.exists_isMeridianLoop_union
    (G₀.1.isCompact_image.isClosed.union hC) (disjoint_union_right.2 ⟨h₀.disjoint, hdC⟩) i
  set F := ψ ∘ toSphereThree
  have hV : ∀ {z}, z ∈ G₀.1.image ∪ C → z ∈ L.toLink.imageᶜ := fun hz hL =>
    hz.elim (disjoint_left.1 h₀.disjoint hL) (disjoint_left.1 hdC hL)
  have him₁ : G₁.1.image ⊆ G₀.1.image ∪ C := fun y hy => by
    have hFy : F y ∈ F '' (G₀.1.image ∪ C) := by
      rw [image_union, hCB, h₀.carried.image_eq]
      exact hsub (h₁.carried.image_eq.subset ⟨y, hy, rfl⟩)
    obtain ⟨z, hz, e⟩ := hFy
    exact hg.injOn_comp_toSphereThree (hV hz) (disjoint_right.1 h₁.disjoint hy) e ▸ hz
  -- the meridian seen off the graph of the triple and the box
  have hmem : ∀ w, F (γ w) ∈ (X.graph.image ∪ B)ᶜ := fun w hw => by
    rw [← hCB, ← h₀.carried.image_eq, ← image_union] at hw
    obtain ⟨z, hz, e⟩ := hw
    exact (γ w).2 (.inr (hg.injOn_comp_toSphereThree (hV hz) (fun h => (γ w).2 (.inl h)) e ▸ hz))
  let δ : C(Circle, ↥(X.graph.image ∪ B)ᶜ) := ⟨fun w => ⟨F (γ w), hmem w⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.2 fun w =>
      ((hg.isLocalDiffeomorphAt_comp_toSphereThree (x := γ w)
        fun h => (γ w).2 (.inl h)).contMDiffAt.continuousAt).comp
        (f := fun w => (γ w : E3)) (continuous_subtype_val.comp γ.continuous).continuousAt) _⟩
  have hres : ∀ (A : Set E3) (hA : A ⊆ G₀.1.image ∪ C),
      ∃ ρ : C(↥(L.toLink.image ∪ (G₀.1.image ∪ C))ᶜ, ↥(L.toLink.image ∪ A)ᶜ),
        ∀ z, (ρ z : E3) = z := fun A hA =>
    ⟨⟨fun z => ⟨z, fun h => z.2 (h.imp_right (@hA _))⟩, by fun_prop⟩, fun _ => rfl⟩
  obtain ⟨ρ₀, hρ₀⟩ := hres _ subset_union_left
  obtain ⟨ρ₁, hρ₁⟩ := hres _ him₁
  have hloop : ∀ t ∈ (univ : Set ℝ), L.curve i t ∈ L.toLink.image :=
    fun t _ => mem_iUnion.2 ⟨i, t, rfl⟩
  have e₀ : g i = X.omega (loopHomologyClass (j.comp δ)) :=
    h₀.degree i _ (j.comp δ) (hγ.restrict (union_subset_union_right _ subset_union_left)
      (fun t ht => .inl (hloop t ht)) ρ₀ hρ₀) fun w =>
      (hj _).trans (congrArg F (hρ₀ (γ w))).symm
  have e₁ : g₁ i = ω' (loopHomologyClass (j'.comp δ)) :=
    h₁.degree i _ (j'.comp δ) (hγ.restrict (union_subset_union_right _ him₁)
      (fun t ht => .inl (hloop t ht)) ρ₁ hρ₁) fun w =>
      (hj' _).trans (congrArg F (hρ₁ (γ w))).symm
  rw [e₀, e₁, ← singularHomologyMap_loopHomologyClass, ← singularHomologyMap_loopHomologyClass,
    hjω]

end Canon.ColouredTriple

end
