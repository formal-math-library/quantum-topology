/-
The first cohomology of a surface with two caps pinched and of the glued surface.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.ExtendedDiscs
import Canon.Lemmas.AlgebraicTopology.LocalPotential
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.VanishUnion
import Canon.Lemmas.RibbonGraph.VoidComplement
import Mathlib.Topology.CompactOpen

/-!
# First cohomology of the pinched surface

When two circles of an extended surface are glued, the glued capped surface and the original one
both map to the surface with the two caps pinched to a point.  On first real cohomology the
pull-back to the glued surface is injective and the pull-back to the original one is surjective.
So a space between the two surfaces that has the cohomology of the pinched surface carries the
Lagrangian subspace of either surface to that of the other.

A class that dies on the glued surface has a potential there; it descends to a potential on the
pinched surface, as is seen in planes about the caps.  A class of the original surface is carried
back along maps of the pinched surface into it: the two caps are collapsed to their centres, and
one centre is pushed onto the other along a path, or, when they lie in two components, one of the
components is sent to a point.

## Main results

* `BordismPresentation.ModularFunctor.Gluing.injective_map_collapse`.
* `BordismPresentation.ModularFunctor.surjective_map_pinch`.
* `BordismPresentation.ModularFunctor.mk_eq_zero_of_potential`, `surjective_map_of_caps`: both in
  the generality which successive gluings need.
* `BordismPresentation.ModularFunctor.Gluing.carried_lagrangian_eq`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Metric Function Topology AlgebraicTopology BordismB SingularSimplex SingularCochain
open BordismB.ParametrizedSurface

noncomputable section

namespace BordismPresentation.ModularFunctor

/-! ### Values of cocycles on images of segments -/

section Segments

variable {X : Type} [TopologicalSpace X] {φ : singularCochain X ℝ 1}

/-- The image of a segment of the plane. -/
def segPath (ι : C(ℂ, X)) (u v : ℂ) : Path (ι u) (ι v) :=
  (Path.segment u v).map ι.continuous

/-- The value of a cocycle on the image of a path of the plane, in terms of segments from the
origin. -/
theorem map_ofPath_map_eq_sub (hφ : φ ∈ oneCocycles X ℝ) (ι : C(ℂ, X)) {u v : ℂ} (δ : Path u v) :
    φ (ofPath (δ.map ι.continuous)) =
      φ (ofPath (segPath ι 0 v)) - φ (ofPath (segPath ι 0 u)) := by
  have h := map_ofPath_eq_of_homotopic hφ
    ((SimplyConnectedSpace.paths_homotopic ((Path.segment 0 u).trans δ) (Path.segment 0 v)).map ι)
  rw [Path.map_trans, map_ofPath_trans hφ] at h
  unfold segPath
  linarith

/-- A cocycle has a potential on the image of the plane under an open embedding. -/
theorem map_ofPath_eq_sub_of_range {ι : C(ℂ, X)} (hι : IsOpenEmbedding ι)
    (hφ : φ ∈ oneCocycles X ℝ) {g : X → ℝ}
    (hg : ∀ z, φ (ofPath (segPath ι 0 z)) = g (ι z) - g (ι 0)) {x y : X} (δ : Path x y)
    (hδ : ∀ t, δ t ∈ range ι) : φ (ofPath δ) = g y - g x := by
  choose δ' hδ' using hδ
  have hc : Continuous δ' := by
    rw [hι.isEmbedding.isInducing.continuous_iff]
    simpa [Function.comp_def, hδ'] using δ.continuous
  obtain rfl : ι (δ' 0) = x := (hδ' 0).trans δ.source
  obtain rfl : ι (δ' 1) = y := (hδ' 1).trans δ.target
  let ε : Path (δ' 0) (δ' 1) := ⟨⟨δ', hc⟩, rfl, rfl⟩
  have e : δ = ε.map ι.continuous := Path.ext (funext fun t => (hδ' t).symm)
  rw [e, map_ofPath_map_eq_sub hφ, hg, hg]
  ring

/-- A cocycle vanishes on a path that stays at one point. -/
theorem map_ofPath_eq_zero_of_forall_eq (hφ : φ ∈ oneCocycles X ℝ) {x y : X} (δ : Path x y)
    (h : ∀ t, δ t = x) : φ (ofPath δ) = 0 := by
  obtain rfl : x = y := by rw [← δ.target, h]
  rw [show δ = Path.refl x from Path.ext (funext h), map_ofPath_refl hφ]

end Segments

variable {S : ParametrizedSurface} {a b : S.index}

/-! ### The pinched surface -/

/-- All points of the two caps have one image in the pinched surface. -/
theorem pinch_eq_of_mem {x y : S.surface.carrier}
    (hx : x ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1)
    (hy : y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1) :
    S.pinch a b x = S.pinch a b y :=
  Quot.sound ⟨hx, hy⟩

/-- Two points with one image are equal or both lie in the two caps. -/
theorem eq_or_mem_of_pinch_eq {x y : S.surface.carrier} (h : S.pinch a b x = S.pinch a b y) :
    x = y ∨ (x ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1 ∧
      y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1) := by
  have key := Quot.eqvGen_exact h
  clear h
  induction key with
  | rel x y h => exact Or.inr h
  | refl x => exact Or.inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm And.symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩

/-- The inside of the surface is open. -/
theorem isOpen_openBody (S : ParametrizedSurface) : IsOpen S.openBody :=
  (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (S.continuousOn_disc i)).isClosed
      ).isOpen_compl

/-- A point outside the open unit disc of an extended disc lies on the surface. -/
theorem mem_body_of_one_le_norm {D : S.index → ℂ → S.surface.carrier}
    (hD : ∀ i, IsOpenEmbedding (D i)) (hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1))
    (hDd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) (i : S.index) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : D i z ∈ S.body := by
  simp only [body, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
  intro j w hw h
  rw [← hDe j (ball_subset_closedBall hw)] at h
  by_cases hij : j = i
  · subst hij
    rw [mem_ball_zero_iff, (hD j).injective h] at hw
    exact absurd hw (not_lt.2 hz)
  · exact disjoint_left.1 (hDd hij) ⟨w, rfl⟩ ⟨z, h.symm⟩

/-- A plane in the surface that avoids the two caps goes onto an open plane of the pinched
surface. -/
theorem isOpenEmbedding_pinch_comp {e : ℂ → S.surface.carrier} (he : IsOpenEmbedding e)
    (hav : ∀ z, e z ∉ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1) :
    IsOpenEmbedding (S.pinch a b ∘ e) := by
  refine .of_continuous_injective_isOpenMap ((S.pinch a b).continuous.comp he.continuous)
    (fun z w h => (eq_or_mem_of_pinch_eq h).elim (fun h => he.injective h)
      fun h => absurd h.1 (hav z)) fun U hU => ?_
  rw [image_comp, ← isQuotientMap_quot_mk.isOpen_preimage]
  convert he.isOpenMap U hU using 1
  ext x
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  rcases eq_or_mem_of_pinch_eq h with rfl | h'
  · exact hy
  · obtain ⟨z, -, rfl⟩ := hy
    exact absurd h'.1 (hav z)

variable {T : ParametrizedSurface}

/-- A point of a disc is the image of one parameter of one disc. -/
theorem disc_eq_disc_imp {i j : S.index} {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : S.disc i z = S.disc j w) : i = j ∧ z = w := by
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, S.injOn_disc i hz hw h⟩
  · exact absurd ⟨w, hw, h.symm⟩
      (disjoint_left.1 (S.disjoint_disc hij) ⟨z, hz, rfl⟩)

/-- The circles lie on the surface. -/
theorem disc_mem_body_of_mem_sphere (i : S.index) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    S.disc i z ∈ S.body := by
  simp only [body, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
  intro j w hw h
  obtain ⟨-, rfl⟩ := disc_eq_disc_imp (ball_subset_closedBall hw) (sphere_subset_closedBall hz) h
  exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hz)

/-- A point of the surface in a closed cap lies on its circle. -/
theorem mem_sphere_of_disc_mem_body (i : S.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h : S.disc i z ∈ S.body) : z ∈ sphere (0 : ℂ) 1 := by
  rw [← ball_union_sphere] at hz
  exact hz.resolve_left fun hb => h (mem_iUnion.2 ⟨i, mem_image_of_mem _ hb⟩)

/-- **A class of the pinched surface with a potential on the surface is zero**, if the potential
takes one value on the two caps.  It is enough to know it on the paths in the surface and on those
inside each of the other caps. -/
theorem mk_eq_zero_of_potential (hab : a ≠ b) (φ : singularCocyclesB ℝ (S.Pinched a b) ℝ 1)
    (g : S.surface.carrier → ℝ) (c0 : ℝ)
    (hgab : ∀ y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1, g y = c0)
    (hbody : ∀ {u v : S.surface.carrier} (γ : Path u v), (∀ t, γ t ∈ S.body) →
      (φ : singularCochain _ ℝ 1) (ofPath (γ.map (S.pinch a b).continuous)) = g v - g u)
    (hdisc : ∀ i, i ≠ a → i ≠ b → ∀ {u v : ℂ} (δ : Path u v), (∀ t, δ t ∈ closedBall 0 1) →
      ∀ γ : Path (S.disc i u) (S.disc i v), (∀ t, γ t = S.disc i (δ t)) →
        (φ : singularCochain _ ℝ 1) (ofPath (γ.map (S.pinch a b).continuous)) =
          g (S.disc i v) - g (S.disc i u)) :
    (Submodule.Quotient.mk φ : singularCohomologyB ℝ (S.Pinched a b) ℝ 1) = 0 := by
  classical
  have hφ := singularCocyclesB_mem_oneCocycles φ
  set q := S.pinch a b
  let g' : S.Pinched a b → ℝ := Quot.lift g fun y y' h => (hgab y h.1).trans (hgab y' h.2).symm
  have hg' : ∀ y, g' (q y) = g y := fun _ => rfl
  obtain ⟨D, hD, hDe, hDd⟩ := exists_extendedDiscs S
  let ι : S.index → C(ℂ, S.Pinched a b) := fun i => q.comp ⟨D i, (hD i).continuous⟩
  -- segments in a cap
  have hcap : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1,
      (φ : singularCochain _ ℝ 1) (ofPath (segPath (ι i) 0 z)) = g (D i z) - g (D i 0) := by
    intro i z hz
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have hseg : ∀ t, Path.segment (0 : ℂ) z t ∈ closedBall (0 : ℂ) 1 := fun t =>
      (convex_closedBall (0 : ℂ) 1).segment_subset h0 hz
        (by rw [← Path.range_segment]; exact mem_range_self t)
    rw [hDe i hz, hDe i h0]
    by_cases hab' : i = a ∨ i = b
    · have hm : ∀ w ∈ closedBall (0 : ℂ) 1,
          S.disc i w ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1 := fun w hw => by
        rcases hab' with rfl | rfl
        · exact Or.inl (mem_image_of_mem _ hw)
        · exact Or.inr (mem_image_of_mem _ hw)
      rw [hgab _ (hm z hz), hgab _ (hm 0 h0), sub_self]
      refine map_ofPath_eq_zero_of_forall_eq hφ _ fun t => ?_
      show q (D i (Path.segment 0 z t)) = q (D i 0)
      rw [hDe i (hseg t), hDe i h0]
      exact pinch_eq_of_mem (hm _ (hseg t)) (hm 0 h0)
    · obtain ⟨hia, hib⟩ := not_or.1 hab'
      let γ : Path (S.disc i 0) (S.disc i z) :=
        { toFun := fun t => S.disc i (Path.segment 0 z t)
          continuous_toFun := (S.continuousOn_disc i).comp_continuous
            (Path.segment (0 : ℂ) z).continuous hseg
          source' := by rw [Path.source]
          target' := by rw [Path.target] }
      have e : segPath (ι i) 0 z = (γ.map q.continuous).cast (congrArg q (hDe i h0))
          (congrArg q (hDe i hz)) :=
        Path.ext (funext fun t => congrArg q (hDe i (hseg t)))
      rw [e, ofPath_cast]
      exact hdisc i hia hib _ hseg γ fun _ => rfl
  -- segments in an extended disc
  have hray : ∀ i z, (φ : singularCochain _ ℝ 1) (ofPath (segPath (ι i) 0 z)) =
      g (D i z) - g (D i 0) := by
    intro i z
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact hcap i z (mem_closedBall_zero_iff.2 hz)
    set u : ℂ := (‖z‖⁻¹ : ℝ) • z with hu
    have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz
    have hnu : ‖u‖ = 1 := by
      rw [hu, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz0.le), inv_mul_cancel₀ hz0.ne']
    have hout : ∀ t : I, 1 ≤ ‖Path.segment u z t‖ := by
      intro t
      have e : Path.segment u z t = ((1 - (t : ℝ)) * ‖z‖⁻¹ + t : ℝ) • z := by
        rw [Path.segment_apply, AffineMap.lineMap_apply_module, hu, smul_smul, ← add_smul]
      have ht := t.2
      rw [e, norm_smul, Real.norm_of_nonneg (add_nonneg (mul_nonneg (by linarith [ht.2])
        (inv_nonneg.2 hz0.le)) ht.1), add_mul, mul_assoc, inv_mul_cancel₀ hz0.ne', mul_one]
      nlinarith [ht.1, ht.2]
    have hin : ∀ t, D i (Path.segment u z t) ∈ S.body := fun t =>
      mem_body_of_one_le_norm hD hDe hDd i (hout t)
    have hpath := hbody ((Path.segment u z).map (hD i).continuous) hin
    have hsub := map_ofPath_map_eq_sub hφ (ι i) (Path.segment u z)
    have he : ((Path.segment u z).map (hD i).continuous).map q.continuous =
        (Path.segment u z).map (ι i).continuous := Path.ext (funext fun _ => rfl)
    rw [he, hsub, hcap i u (mem_closedBall_zero_iff.2 hnu.le)] at hpath
    linarith
  -- a potential downstairs
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ _ ℝ _ fun p γ => ?_
  show (φ : singularCochain _ ℝ 1) (ofPath γ) = 0
  rw [map_ofPath_eq_sub_of_local hφ g' ?_ γ, sub_self]
  intro p'
  obtain ⟨y, rfl⟩ := Quot.mk_surjective p'
  by_cases hy : y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1
  · -- at the pinched point
    set W : Set S.surface.carrier := range (D a) ∪ range (D b) with hW
    have hcapsW : S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1 ⊆ W := by
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact Or.inl ⟨w, hDe a hw⟩
      · exact Or.inr ⟨w, hDe b hw⟩
    have hsat : q ⁻¹' (q '' W) = W := by
      refine subset_antisymm (fun y ⟨x, hx, h⟩ => ?_) (subset_preimage_image _ _)
      rcases eq_or_mem_of_pinch_eq h with rfl | h'
      · exact hx
      · exact hcapsW h'.2
    have hN : IsOpen (q '' W) := by
      rw [← isQuotientMap_quot_mk.isOpen_preimage]
      show IsOpen (q ⁻¹' (q '' W))
      rw [hsat]
      exact (hD a).isOpen_range.union (hD b).isOpen_range
    refine ⟨q '' W, hN.mem_nhds (mem_image_of_mem q (hcapsW hy)), ?_⟩
    let Ea := (hD a).toOpenPartialHomeomorph (D a)
    let Eb := (hD b).toOpenPartialHomeomorph (D b)
    let K₀ : I × S.surface.carrier → S.Pinched a b := fun p =>
      if p.2 ∈ range (D a) then ι a ((p.1 : ℝ) • Ea.symm p.2)
      else ι b ((p.1 : ℝ) • Eb.symm p.2)
    have hKa : ∀ (t : I) z, K₀ (t, D a z) = ι a ((t : ℝ) • z) := fun t z => by
      simp only [K₀, if_pos (mem_range_self z)]
      exact congrArg (fun w => ι a ((t : ℝ) • w)) (Ea.left_inv (x := z) (by simp [Ea]))
    have hKb : ∀ (t : I) z, K₀ (t, D b z) = ι b ((t : ℝ) • z) := fun t z => by
      simp only [K₀, if_neg (disjoint_right.1 (hDd hab) (mem_range_self z))]
      exact congrArg (fun w => ι b ((t : ℝ) • w)) (Eb.left_inv (x := z) (by simp [Eb]))
    have hstar : ∀ (i : S.index), i = a ∨ i = b → ∀ w ∈ closedBall (0 : ℂ) 1,
        ι i w = ι a 0 := by
      intro i hi w hw
      show q (D i w) = q (D a 0)
      rw [hDe i hw, hDe a (mem_closedBall_self zero_le_one)]
      refine pinch_eq_of_mem ?_ (Or.inl (mem_image_of_mem _ (mem_closedBall_self zero_le_one)))
      rcases hi with rfl | rfl
      · exact Or.inl (mem_image_of_mem _ hw)
      · exact Or.inr (mem_image_of_mem _ hw)
    have hKcap : ∀ t, ∀ y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1,
        K₀ (t, y) = ι a 0 := by
      have hm : ∀ (t : I) (w : ℂ), w ∈ closedBall (0 : ℂ) 1 → (t : ℝ) • w ∈ closedBall (0 : ℂ) 1 :=
        fun t w hw => by
          rw [mem_closedBall_zero_iff] at hw ⊢
          rw [norm_smul, Real.norm_of_nonneg t.2.1]
          exact mul_le_one₀ t.2.2 (norm_nonneg _) hw
      rintro t _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [← hDe a hw, hKa]
        exact hstar a (Or.inl rfl) _ (hm t w hw)
      · rw [← hDe b hw, hKb]
        exact hstar b (Or.inr rfl) _ (hm t w hw)
    have hK₀ : ∀ (t : I) (x y : S.surface.carrier), q x = q y → K₀ (t, x) = K₀ (t, y) :=
      fun t x y h => by
        rcases eq_or_mem_of_pinch_eq h with rfl | h'
        · rfl
        · rw [hKcap t x h'.1, hKcap t y h'.2]
    have hout : ∀ n : S.Pinched a b, q n.out = n := fun n => Quot.out_eq n
    let K : C(I × ↥(q '' W), S.Pinched a b) :=
      ⟨fun p => K₀ (p.1, (p.2 : S.Pinched a b).out), by
        refine (isQuotientMap_quot_mk.restrictPreimage_isOpen hN).continuous_lift_prod_right ?_
        have : Continuous fun p : I × ↥(q ⁻¹' (q '' W)) => K₀ (p.1, p.2.1) := by
          refine continuous_iff_continuousAt.2 fun p => ?_
          have hp : p.2.1 ∈ W := hsat.subset p.2.2
          rcases hp with hp | hp
          · have : ContinuousOn K₀ (univ ×ˢ range (D a)) := by
              refine ((ι a).continuous.comp_continuousOn ((continuous_subtype_val.comp
                continuous_fst).continuousOn.smul ((Ea.continuousOn_symm.comp
                  continuous_snd.continuousOn fun x hx => ?_)))).congr fun x hx => if_pos hx.2
              simpa [Ea] using hx.2
            exact (this.continuousAt ((isOpen_univ.prod (hD a).isOpen_range).mem_nhds
              ⟨trivial, hp⟩)).comp (x := p) (f := fun p => (p.1, p.2.1)) (by fun_prop)
          · have : ContinuousOn K₀ (univ ×ˢ range (D b)) := by
              refine ((ι b).continuous.comp_continuousOn ((continuous_subtype_val.comp
                continuous_fst).continuousOn.smul ((Eb.continuousOn_symm.comp
                  continuous_snd.continuousOn fun x hx => ?_)))).congr fun x hx =>
                    if_neg (disjoint_right.1 (hDd hab) hx.2)
              simpa [Eb] using hx.2
            exact (this.continuousAt ((isOpen_univ.prod (hD b).isOpen_range).mem_nhds
              ⟨trivial, hp⟩)).comp (x := p) (f := fun p => (p.1, p.2.1)) (by fun_prop)
        refine this.congr fun p => hK₀ p.1 _ _ ?_
        exact (hout _).symm⟩
    have hK0 : ∀ n, K (0, n) = ι a 0 := by
      rintro ⟨_, x, hx, rfl⟩
      show K₀ (0, (q x).out) = ι a 0
      rw [hK₀ 0 _ _ (hout (q x))]
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hKa, Icc.coe_zero, zero_smul]
      · rw [hKb, Icc.coe_zero, zero_smul]
        exact hstar b (Or.inr rfl) 0 (mem_closedBall_self zero_le_one)
    have hK1 : ∀ n : ↥(q '' W), K (1, n) = n := by
      rintro ⟨_, x, hx, rfl⟩
      show K₀ (1, (q x).out) = q x
      rw [hK₀ 1 _ _ (hout (q x))]
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hKa, Icc.coe_one, one_smul]
        rfl
      · rw [hKb, Icc.coe_one, one_smul]
        rfl
    have hval : ∀ n : ↥(q '' W), ∃ γ : Path (ι a 0) (n : S.Pinched a b),
        (∀ t, γ t = K (t, n)) ∧
          (φ : singularCochain _ ℝ 1) (ofPath γ) = g' n - g' (ι a 0) := by
      rintro ⟨_, x, hx, rfl⟩
      obtain ⟨i, hi, w, rfl⟩ : ∃ i, (i = a ∨ i = b) ∧ ∃ w, D i w = x := by
        rcases hx with h | h
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr rfl, h⟩
      refine ⟨(segPath (ι i) 0 w).cast (hstar i hi 0 (mem_closedBall_self zero_le_one)).symm rfl,
        fun t => ?_, ?_⟩
      · show q (D i (Path.segment 0 w t)) = K₀ (t, (q (D i w)).out)
        rw [hK₀ t _ _ (hout (q (D i w))), Path.segment_apply, AffineMap.lineMap_apply_module,
          smul_zero, zero_add]
        rcases hi with rfl | rfl
        · exact (hKa t w).symm
        · exact (hKb t w).symm
      · rw [ofPath_cast, hray]
        show g (D i w) - g (D i 0) = g (D i w) - g' (ι a 0)
        rw [show g (D i 0) = g' (ι i 0) from rfl, hstar i hi 0 (mem_closedBall_self zero_le_one)]
    intro u v δ hδ
    obtain ⟨γu, hγu, hu⟩ := hval ⟨u, δ.source ▸ hδ 0⟩
    obtain ⟨γv, hγv, hv⟩ := hval ⟨v, δ.target ▸ hδ 1⟩
    rw [map_ofPath_eq_sub_of_cone hφ K hK0 hK1 δ hδ γu γv
      (fun t => by simp only [hγu, δ.source]) (fun t => by simp only [hγv, δ.target]), hu, hv]
    ring
  · -- away from it
    obtain ⟨e, he, hye, hav, heg⟩ : ∃ e : C(ℂ, S.surface.carrier), IsOpenEmbedding e ∧
        y ∈ range e ∧
        (∀ z, e z ∉ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1) ∧
        ∀ z, (φ : singularCochain _ ℝ 1) (ofPath (segPath (q.comp e) 0 z)) =
          g (e z) - g (e 0) := by
      by_cases hy' : y ∈ S.openBody
      · obtain ⟨E, hyE⟩ := hasPlaneCharts S.surface y
        obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1
          (E.symm.isOpen_inter_preimage (isOpen_openBody S)) (E y)
          ⟨E.map_source hyE, by rw [mem_preimage, E.left_inv hyE]; exact hy'⟩
        let B := (OpenPartialHomeomorph.univBall (E y) r).trans E.symm
        have hBs : B.source = univ := by
          refine eq_univ_of_forall fun z => ⟨by simp, ?_⟩
          have := (OpenPartialHomeomorph.univBall (E y) r).map_source (x := z) (by simp)
          rw [OpenPartialHomeomorph.univBall_target _ hr] at this
          exact (hrsub this).1
        have hmem : ∀ z, B z ∈ S.openBody := fun z => by
          have := (OpenPartialHomeomorph.univBall (E y) r).map_source (x := z) (by simp)
          rw [OpenPartialHomeomorph.univBall_target _ hr] at this
          exact (hrsub this).2
        have hsub : S.openBody ⊆ S.body := compl_subset_compl.2
          (iUnion_mono fun i => image_mono ball_subset_closedBall)
        refine ⟨⟨B, (B.isOpenEmbedding hBs).continuous⟩, B.isOpenEmbedding hBs,
          ⟨0, ?_⟩, ?_, fun z => ?_⟩
        · show E.symm (OpenPartialHomeomorph.univBall (E y) r 0) = y
          rw [OpenPartialHomeomorph.univBall_apply_zero, E.left_inv hyE]
        · rintro z (h | h)
          · exact hmem z (mem_iUnion.2 ⟨a, h⟩)
          · exact hmem z (mem_iUnion.2 ⟨b, h⟩)
        · have h := hbody ((Path.segment 0 z).map (B.isOpenEmbedding hBs).continuous)
            fun t => hsub (hmem _)
          refine Eq.trans ?_ h
          rw [show ((Path.segment 0 z).map (B.isOpenEmbedding hBs).continuous).map q.continuous =
            segPath (q.comp ⟨B, (B.isOpenEmbedding hBs).continuous⟩) 0 z from
              Path.ext (funext fun _ => rfl)]
      · obtain ⟨i, w, hw, rfl⟩ : ∃ i, ∃ w ∈ closedBall (0 : ℂ) 1, S.disc i w = y := by
          simpa [openBody] using hy'
        have hia : i ≠ a := fun h => hy (h ▸ Or.inl (mem_image_of_mem _ hw))
        have hib : i ≠ b := fun h => hy (h ▸ Or.inr (mem_image_of_mem _ hw))
        refine ⟨⟨D i, (hD i).continuous⟩, hD i, ⟨w, hDe i hw⟩, ?_, hray i⟩
        rintro z (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
        · exact disjoint_left.1 (hDd hia) ⟨z, h.symm⟩ ⟨v, hDe a hv⟩
        · exact disjoint_left.1 (hDd hib) ⟨z, h.symm⟩ ⟨v, hDe b hv⟩
    have hι : IsOpenEmbedding (q.comp e) := isOpenEmbedding_pinch_comp he hav
    exact ⟨range (q.comp e), hι.isOpen_range.mem_nhds (hye.imp fun _ h => congrArg q h),
      fun u v δ hδ => map_ofPath_eq_sub_of_range hι hφ (g := g') (fun z => heg z) δ hδ⟩


namespace Gluing

variable (G : ParametrizedSurface.Gluing S a b T)

/-- **A class of the pinched surface that dies on the glued surface is zero.** -/
theorem injective_map_collapse :
    Injective (singularCohomologyB.map ℝ ℝ 1 G.collapse) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  have hφ := singularCocyclesB_mem_oneCocycles φ
  -- a potential on the glued surface
  obtain ⟨F, hF⟩ : ∃ F : T.surface.carrier → ℝ, ∀ (u v : T.surface.carrier) (γ : Path u v),
      (φ : singularCochain _ ℝ 1) (ofPath (γ.map G.collapse.continuous)) = F v - F u := by
    obtain ⟨F, hF⟩ := exists_potential_of_forall_ofPath_eq_zero
      (U := (univ : Set T.surface.carrier))
      (singularCocyclesB_mem_oneCocycles (singularCocycleMap ℝ ℝ 1 G.collapse φ))
      fun u γ _ => by
        have h := congrArg (singularCohomologyB.evalLoop ℝ ℝ γ) hx
        rw [map_zero] at h
        exact h
    refine ⟨F, fun u v γ => ?_⟩
    rw [← toSSet_map_ofPath G.collapse γ]
    exact hF u v γ fun _ => mem_univ _
  set q := S.pinch a b
  set c0 := F (G.toFun (S.disc a 1))
  have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  -- the paths on the surface lift
  have hlift : ∀ {u v : S.surface.carrier} (γ : Path u v), (∀ t, γ t ∈ S.body) →
      (φ : singularCochain _ ℝ 1) (ofPath (γ.map q.continuous)) =
        F (G.toFun v) - F (G.toFun u) := by
    intro u v γ hγ
    have hu : u ∈ S.body := γ.source ▸ hγ 0
    have hv : v ∈ S.body := γ.target ▸ hγ 1
    let ε : Path (G.toFun u) (G.toFun v) :=
      { toFun := fun t => G.toFun (γ t)
        continuous_toFun := G.continuousOn_toFun.comp_continuous γ.continuous hγ
        source' := by rw [γ.source]
        target' := by rw [γ.target] }
    have e : γ.map q.continuous = (ε.map G.collapse.continuous).cast
        (G.collapse_toFun u hu).symm (G.collapse_toFun v hv).symm :=
      Path.ext (funext fun t => (G.collapse_toFun _ (hγ t)).symm)
    rw [e, ofPath_cast, hF]
  -- the two glued circles have one value
  have hcirc : ∀ i, i = a ∨ i = b → ∀ w ∈ sphere (0 : ℂ) 1, F (G.toFun (S.disc i w)) = c0 := by
    have hA : ∀ w ∈ sphere (0 : ℂ) 1, F (G.toFun (S.disc a w)) = c0 := by
      intro w hw
      obtain ⟨δ, hδ⟩ := (isPathConnected_sphere (x := (0 : ℂ))
        (by rw [Complex.rank_real_complex]; norm_num) zero_le_one).joinedIn 1 h1s w hw
      let ε : Path (S.disc a 1) (S.disc a w) :=
        { toFun := fun t => S.disc a (δ t)
          continuous_toFun := (S.continuousOn_disc a).comp_continuous δ.continuous
            fun t => sphere_subset_closedBall (hδ t)
          source' := by rw [δ.source]
          target' := by rw [δ.target] }
      have h := hlift ε fun t => disc_mem_body_of_mem_sphere a (hδ t)
      rw [map_ofPath_eq_zero_of_forall_eq hφ _ fun t => pinch_eq_of_mem
        (Or.inl (mem_image_of_mem _ (sphere_subset_closedBall (hδ t))))
        (Or.inl (mem_image_of_mem _ (sphere_subset_closedBall h1s)))] at h
      linarith
    rintro i (rfl | rfl) w hw
    · exact hA w hw
    · have hw' : -starRingEnd ℂ w ∈ sphere (0 : ℂ) 1 := by simpa using hw
      rw [← hA _ hw']
      refine congrArg F (((G.toFun_eq_iff _ (disc_mem_body_of_mem_sphere a hw') _
        (disc_mem_body_of_mem_sphere i hw)).2 (Or.inr (Or.inl ⟨_, hw', rfl, ?_⟩))).symm)
      simp
  -- the potential upstairs
  let g : S.surface.carrier → ℝ := fun y =>
    if y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1 then c0
    else if h : ∃ j, ∃ z ∈ closedBall (0 : ℂ) 1, S.disc (G.keep j) z = y
      then F (T.disc h.choose h.choose_spec.choose) else F (G.toFun y)
  have hgab : ∀ y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1, g y = c0 :=
    fun y hy => if_pos hy
  have hkeep : ∀ j, G.keep j ≠ a ∧ G.keep j ≠ b := fun j => by
    have h : G.keep j ∈ ({a, b}ᶜ : Set S.index) := G.range_keep ▸ mem_range_self j
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff] at h
    tauto
  have hnab : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      S.disc (G.keep j) z ∉ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1 := by
    rintro j z hz (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    · exact (hkeep j).1 (disc_eq_disc_imp hz hw h.symm).1
    · exact (hkeep j).2 (disc_eq_disc_imp hz hw h.symm).1
  have hgkeep : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      g (S.disc (G.keep j) z) = F (T.disc j z) := by
    intro j z hz
    have h : ∃ j', ∃ z' ∈ closedBall (0 : ℂ) 1, S.disc (G.keep j') z' = S.disc (G.keep j) z :=
      ⟨j, z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := disc_eq_disc_imp h.choose_spec.choose_spec.1 hz
      h.choose_spec.choose_spec.2
    simp only [g, if_neg (hnab j z hz), dif_pos h]
    exact congrArg₂ (fun i w => F (T.disc i w)) (G.injective_keep h1) h2
  have hgbody : ∀ y ∈ S.body, g y = F (G.toFun y) := by
    intro y hy
    by_cases h : y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1
    · rw [hgab y h]
      rcases h with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact (hcirc a (Or.inl rfl) z (mem_sphere_of_disc_mem_body a hz hy)).symm
      · exact (hcirc b (Or.inr rfl) z (mem_sphere_of_disc_mem_body b hz hy)).symm
    · by_cases h' : ∃ j, ∃ z ∈ closedBall (0 : ℂ) 1, S.disc (G.keep j) z = y
      · obtain ⟨j, z, hz, rfl⟩ := h'
        rw [hgkeep j z hz, G.toFun_disc j z (mem_sphere_of_disc_mem_body _ hz hy)]
      · simp only [g, if_neg h, dif_neg h']
  refine mk_eq_zero_of_potential G.ne φ g c0 hgab ?_ ?_
  · intro u v γ hγ
    rw [hlift γ hγ, hgbody u (γ.source ▸ hγ 0), hgbody v (γ.target ▸ hγ 1)]
  · intro i hia hib u v δ hδ γ hγ
    have hu : u ∈ closedBall (0 : ℂ) 1 := δ.source ▸ hδ 0
    have hv : v ∈ closedBall (0 : ℂ) 1 := δ.target ▸ hδ 1
    obtain ⟨j, rfl⟩ : i ∈ range G.keep := by
      rw [G.range_keep]
      simp [hia, hib]
    rw [hgkeep j v hv, hgkeep j u hu]
    let ε : Path (T.disc j u) (T.disc j v) :=
      { toFun := fun t => T.disc j (δ t)
        continuous_toFun := (T.continuousOn_disc j).comp_continuous δ.continuous hδ
        source' := by rw [δ.source]
        target' := by rw [δ.target] }
    have e : γ.map q.continuous = (ε.map G.collapse.continuous).cast
        (G.collapse_disc j u hu).symm (G.collapse_disc j v hv).symm :=
      Path.ext (funext fun t => (congrArg q (hγ t)).trans (G.collapse_disc j _ (hδ t)).symm)
    rw [e, ofPath_cast, hF]

end Gluing

/-! ### Maps of the pinched surface into the surface -/

section Edit

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {D : ℂ → X}

open Classical in
/-- The map `f` changed on the range of `D` into `g`. -/
def editPlane (hD : IsOpenEmbedding D) (g : Y × ℂ → Z) (f : Y × X → Z) : Y × X → Z := fun p =>
  if p.2 ∈ range D then g (p.1, (hD.toOpenPartialHomeomorph D).symm p.2) else f p

variable (hD : IsOpenEmbedding D) (g : Y × ℂ → Z) (f : Y × X → Z)

omit [TopologicalSpace Y] [TopologicalSpace Z] in
/-- The changed map on the plane. -/
theorem editPlane_apply (y : Y) (z : ℂ) : editPlane hD g f (y, D z) = g (y, z) := by
  rw [editPlane, if_pos (mem_range_self z)]
  exact congrArg (fun w => g (y, w))
    ((hD.toOpenPartialHomeomorph D).left_inv (x := z) (by simp))

omit [TopologicalSpace Y] [TopologicalSpace Z] in
/-- The changed map off the plane. -/
theorem editPlane_of_notMem (y : Y) {x : X} (hx : x ∉ range D) :
    editPlane hD g f (y, x) = f (y, x) :=
  if_neg hx

variable [T2Space X]

/-- A change inside a bounded part of the plane is continuous. -/
theorem continuous_editPlane (R : ℝ) (hg : Continuous g) (hf : Continuous f)
    (h : ∀ y z, R ≤ ‖z‖ → g (y, z) = f (y, D z)) : Continuous (editPlane hD g f) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 ∈ range D
  · refine ContinuousOn.continuousAt ?_ ((isOpen_univ.prod hD.isOpen_range).mem_nhds ⟨trivial, hp⟩)
    refine ((hg.comp_continuousOn (continuous_fst.continuousOn.prodMk
      ((hD.toOpenPartialHomeomorph D).continuousOn_symm.comp continuous_snd.continuousOn
        fun x hx => ?_)))).congr fun x hx => if_pos hx.2
    simpa using hx.2
  · refine hf.continuousAt.congr (Filter.eventuallyEq_of_mem
      ((isOpen_univ.prod
        ((isCompact_closedBall (0 : ℂ) R).image hD.continuous).isClosed.isOpen_compl
        ).mem_nhds ⟨trivial, fun h' => hp (image_subset_range _ _ h')⟩) fun x hx => ?_)
    by_cases hxr : x.2 ∈ range D
    · obtain ⟨z, hz⟩ := hxr
      rw [show x = (x.1, D z) from Prod.ext rfl hz.symm, editPlane_apply]
      refine (h _ z (not_lt.1 fun hlt => hx.2 ⟨z, ?_, hz⟩)).symm
      exact mem_closedBall_zero_iff.2 hlt.le
    · exact (if_neg hxr).symm

end Edit

/-- The radial profile of a collapse: `0` up to radius two, `1` from radius three on. -/
def collapseProfile (z : ℂ) : ℝ := min 1 (max 0 (‖z‖ - 2))

theorem collapseProfile_of_le {z : ℂ} (h : ‖z‖ ≤ 2) : collapseProfile z = 0 := by
  rw [collapseProfile, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem collapseProfile_of_ge {z : ℂ} (h : 3 ≤ ‖z‖) : collapseProfile z = 1 := by
  rw [collapseProfile, max_eq_right (by linarith), min_eq_left (by linarith)]

theorem continuous_collapseProfile : Continuous collapseProfile :=
  continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))

/-- **Every class of a space made from the surface comes from the space with the two caps pinched
further**, when making it does not touch two extended discs about these caps and every map which
is constant on the caps factors through the pinching. -/
theorem surjective_map_of_caps (S : ParametrizedSurface) {a b : S.index} (hab : a ≠ b)
    {D : S.index → ℂ → S.surface.carrier} (hD : ∀ i, IsOpenEmbedding (D i))
    (hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1))
    (hDd : Pairwise fun i j => Disjoint (range (D i)) (range (D j)))
    {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] [LocallyPathConnectedSpace Z]
    (p : C(S.surface.carrier, Z)) (hp : IsQuotientMap p)
    (hinj : ∀ x ∈ range (D a) ∪ range (D b), ∀ y, p y = p x → y = x) (π : C(Z, W))
    (hπ : ∀ (m : C(Z, Z)) (c : Z),
      (∀ x ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1, m (p x) = c) →
        ∃ m' : C(W, Z), m'.comp π = m) :
    Surjective (singularCohomologyB.map ℝ ℝ 1 π) := by
  classical
  let shrink : S.index → I × ℂ → Z := fun i q =>
    p (D i (((1 - (q.1 : ℝ)) + q.1 * collapseProfile q.2) • q.2))
  have hsc : ∀ i, Continuous (shrink i) := fun i =>
    p.continuous.comp <| (hD i).continuous.comp (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_collapseProfile.comp continuous_snd))).smul continuous_snd)
  have hsfar : ∀ i (t : I) z, 3 ≤ ‖z‖ → shrink i (t, z) = p (D i z) := fun i t z hz => by
    simp [shrink, collapseProfile_of_ge hz]
  have hs1 : ∀ i z, ‖z‖ ≤ 2 → shrink i (1, z) = p (D i 0) := fun i z hz => by
    simp [shrink, collapseProfile_of_le hz]
  have hda : ∀ z, D b z ∉ range (D a) := fun z => disjoint_right.1 (hDd hab) (mem_range_self z)
  have hdb : ∀ z, D a z ∉ range (D b) := fun z => disjoint_left.1 (hDd hab) (mem_range_self z)
  -- a change inside the two planes descends
  have hdesc : ∀ F : I × S.surface.carrier → Z, Continuous F →
      (∀ t x, x ∉ range (D a) ∪ range (D b) → F (t, x) = p x) →
      ∃ G : C(I × Z, Z), ∀ t x, G (t, p x) = F (t, x) := by
    intro F hF hoff
    have hwd : ∀ t x y, p x = p y → F (t, x) = F (t, y) := fun t x y h => by
      by_cases hx : x ∈ range (D a) ∪ range (D b)
      · rw [hinj x hx y h.symm]
      by_cases hy : y ∈ range (D a) ∪ range (D b)
      · rw [hinj y hy x h]
      rw [hoff t x hx, hoff t y hy, h]
    choose sel hsel using hp.surjective
    have hG : ∀ t x, F (t, sel (p x)) = F (t, x) := fun t x => hwd t _ _ (hsel _)
    refine ⟨⟨fun q => F (q.1, sel q.2), hp.continuous_lift_prod_right ?_⟩, hG⟩
    exact hF.congr fun q => (hG q.1 q.2).symm
  -- collapse both caps to their centres
  let H₁ : I × S.surface.carrier → Z := editPlane (hD a) (shrink a) fun q => p q.2
  have hH₁ : Continuous H₁ := continuous_editPlane (hD a) _ _ 3 (hsc a)
    (p.continuous.comp continuous_snd) fun t z hz => hsfar a t z hz
  have hH₁b : ∀ t z, H₁ (t, D b z) = p (D b z) := fun t z =>
    editPlane_of_notMem (hD a) _ _ t (hda z)
  let H₂ : I × S.surface.carrier → Z := editPlane (hD b) (shrink b) H₁
  have hH₂ : Continuous H₂ :=
    continuous_editPlane (hD b) _ _ 3 (hsc b) hH₁ fun t z hz => by rw [hsfar b t z hz, hH₁b]
  have hH₂a : ∀ t z, H₂ (t, D a z) = shrink a (t, z) := fun t z => by
    rw [show H₂ (t, D a z) = H₁ (t, D a z) from editPlane_of_notMem (hD b) _ _ t (hdb z)]
    exact editPlane_apply (hD a) _ _ t z
  have hH₂b : ∀ t z, H₂ (t, D b z) = shrink b (t, z) := fun t z =>
    editPlane_apply (hD b) _ _ t z
  have hH₂off : ∀ t x, x ∉ range (D a) ∪ range (D b) → H₂ (t, x) = p x := fun t x hx =>
    (editPlane_of_notMem (hD b) _ _ _ fun h => hx (Or.inr h)).trans
      (editPlane_of_notMem (hD a) _ _ _ fun h => hx (Or.inl h))
  obtain ⟨K₂, hK₂⟩ := hdesc H₂ hH₂ hH₂off
  let k : C(Z, Z) :=
    ⟨fun x => K₂ (1, x), K₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hk : singularCohomologyB.map ℝ ℝ 1 k = LinearMap.id := by
    rw [← singularCohomologyB.map_id]
    refine (singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1
      ⟨{ toContinuousMap := K₂, map_zero_left := fun z => ?_,
         map_one_left := fun _ => rfl }⟩).symm
    obtain ⟨x, rfl⟩ := hp.surjective z
    show K₂ (0, p x) = p x
    rw [hK₂]
    by_cases hxa : x ∈ range (D a)
    · obtain ⟨z, rfl⟩ := hxa
      rw [hH₂a]
      simp [shrink]
    by_cases hxb : x ∈ range (D b)
    · obtain ⟨z, rfl⟩ := hxb
      rw [hH₂b]
      simp [shrink]
    exact hH₂off _ _ (by simp [hxa, hxb])
  have hka : ∀ w ∈ closedBall (0 : ℂ) 1, k (p (S.disc a w)) = p (D a 0) := fun w hw => by
    show K₂ (1, p (S.disc a w)) = _
    rw [hK₂, ← hDe a hw, hH₂a, hs1 a w (by linarith [mem_closedBall_zero_iff.1 hw])]
  have hkb : ∀ w ∈ closedBall (0 : ℂ) 1, k (p (S.disc b w)) = p (D b 0) := fun w hw => by
    show K₂ (1, p (S.disc b w)) = _
    rw [hK₂, ← hDe b hw, hH₂b, hs1 b w (by linarith [mem_closedBall_zero_iff.1 hw])]
  -- maps that identify the two caps factor through the pinching
  have hfac : ∀ (m : C(Z, Z)) (c : Z),
      (∀ w ∈ closedBall (0 : ℂ) 1, m (p (S.disc a w)) = c ∧ m (p (S.disc b w)) = c) →
      ∀ x, singularCohomologyB.map ℝ ℝ 1 m x ∈
        LinearMap.range (singularCohomologyB.map ℝ ℝ 1 π) := by
    intro m c hm x
    obtain ⟨m', rfl⟩ := hπ m c (by
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [(hm w hw).1, (hm w hw).2])
    exact ⟨singularCohomologyB.map ℝ ℝ 1 m' x, by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]⟩
  intro x
  suffices h : singularCohomologyB.map ℝ ℝ 1 k x ∈
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1 π) by
    rwa [hk] at h
  by_cases hcomp : p (D a 0) ∈ connectedComponent (p (D b 0))
  · -- push the centre of `b` onto that of `a`
    obtain ⟨γ⟩ : Joined (p (D a 0)) (p (D b 0)) := by
      have h : p (D a 0) ∈ pathComponent (p (D b 0)) := by
        rwa [pathComponent_eq_connectedComponent]
      exact h.symm
    let finger : I × ℂ → Z := fun q =>
      if ‖q.2‖ ≤ 2 then γ (max q.1 (projIcc 0 1 zero_le_one (‖q.2‖ - 1)))
      else shrink b (1, q.2)
    have hmax : ∀ (t : I), max t (1 : I) = 1 := fun t => max_eq_right t.2.2
    have hfc : Continuous finger := by
      refine Continuous.if_le (γ.continuous.comp (continuous_fst.max (continuous_projIcc.comp
        ((continuous_norm.comp continuous_snd).sub continuous_const))))
        ((hsc b).comp (continuous_const.prodMk continuous_snd))
        (continuous_norm.comp continuous_snd) continuous_const fun q hq => ?_
      have h1 : projIcc (0 : ℝ) 1 zero_le_one (‖q.2‖ - 1) = 1 := by
        rw [hq]
        exact projIcc_of_right_le _ (by norm_num)
      show γ (max q.1 _) = _
      rw [h1, hmax, γ.target]
      exact (hs1 b q.2 hq.le).symm
    let F : I × S.surface.carrier → Z :=
      editPlane (hD b) finger fun q => H₂ (1, q.2)
    have hF : Continuous F := continuous_editPlane (hD b) _ _ 3 hfc
      (hH₂.comp (continuous_const.prodMk continuous_snd)) fun t z hz => by
        rw [show finger (t, z) = shrink b (1, z) from if_neg (by linarith), hsfar b _ z hz]
        show p (D b z) = H₂ (1, D b z)
        rw [hH₂b, hsfar b _ z hz]
    obtain ⟨K, hK⟩ := hdesc F hF fun t x hx =>
      (editPlane_of_notMem (hD b) _ _ _ fun h => hx (Or.inr h)).trans (hH₂off _ _ hx)
    let m : C(Z, Z) :=
      ⟨fun z => K (0, z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hK1 : ∀ z, K (1, z) = k z := fun z => by
      obtain ⟨y, rfl⟩ := hp.surjective z
      show _ = K₂ (1, p y)
      rw [hK, hK₂]
      by_cases hy : y ∈ range (D b)
      · obtain ⟨z, rfl⟩ := hy
        rw [show F (1, D b z) = finger (1, z) from editPlane_apply (hD b) _ _ 1 z, hH₂b]
        by_cases hz : ‖z‖ ≤ 2
        · rw [show finger (1, z) = γ (max 1 (projIcc 0 1 zero_le_one (‖z‖ - 1))) from if_pos hz,
            show ∀ s : I, max 1 s = 1 from fun s => max_eq_left s.2.2, γ.target, hs1 b z hz]
        · exact if_neg hz
      · exact editPlane_of_notMem (hD b) _ _ _ hy
    have hmk : singularCohomologyB.map ℝ ℝ 1 m = singularCohomologyB.map ℝ ℝ 1 k :=
      singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1
        ⟨{ toContinuousMap := K, map_zero_left := fun _ => rfl, map_one_left := hK1 }⟩
    rw [← hmk]
    refine hfac m (p (D a 0)) (fun w hw => ⟨?_, ?_⟩) x
    · show K (0, p (S.disc a w)) = _
      rw [hK, ← hDe a hw, show F (0, D a w) = H₂ (1, D a w) from
        editPlane_of_notMem (hD b) _ _ _ (hdb w), hH₂a,
        hs1 a w (by linarith [mem_closedBall_zero_iff.1 hw])]
    · show K (0, p (S.disc b w)) = _
      have hw1 := mem_closedBall_zero_iff.1 hw
      rw [hK, ← hDe b hw, show F (0, D b w) = finger (0, w) from editPlane_apply (hD b) _ _ 0 w,
        show finger (0, w) = γ (max 0 (projIcc 0 1 zero_le_one (‖w‖ - 1))) from
          if_pos (by linarith), projIcc_of_le_left _ (by linarith)]
      exact (congrArg γ (max_self _)).trans γ.source
  · -- send one component to a point
    set K := connectedComponent (p (D b 0))
    have hKclopen : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    let m₁ : C(Z, Z) :=
      ⟨K.piecewise k fun _ => p (D b 0), continuous_piecewise
        (by simp [hKclopen.frontier_eq]) k.continuous.continuousOn continuousOn_const⟩
    let m₂ : C(Z, Z) :=
      ⟨K.piecewise (fun _ => p (D a 0)) k, continuous_piecewise
        (by simp [hKclopen.frontier_eq]) continuousOn_const k.continuous.continuousOn⟩
    have hin : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1,
        (p (S.disc i w) ∈ K ↔ p (D i 0) ∈ K) := fun i w hw => by
      have hc : connectedComponent (p (D i w)) = connectedComponent (p (D i 0)) :=
        connectedComponent_eq_iff_mem.2 ((isConnected_range
          (p.continuous.comp (hD i).continuous)).isPreconnected.subset_connectedComponent
            (mem_range_self 0) (mem_range_self w))
      rw [← hDe i hw, ← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem, hc]
    have hb : p (D b 0) ∈ K := mem_connectedComponent
    have hsum : singularCohomologyB.map ℝ ℝ 1 k x =
        singularCohomologyB.map ℝ ℝ 1 m₁ x + singularCohomologyB.map ℝ ℝ 1 m₂ x := by
      rw [← sub_eq_zero]
      refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ _ ℝ _ fun q γ => ?_
      rw [map_sub, map_add, singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map,
        singularCohomologyB.evalLoop_map]
      have hγ : ∀ t, (γ t ∈ K ↔ q ∈ K) := fun t => by
        have hc : connectedComponent (γ t) = connectedComponent q :=
          connectedComponent_eq_iff_mem.2 ((isConnected_range γ.continuous).isPreconnected
            |>.subset_connectedComponent ⟨0, γ.source⟩ (mem_range_self t))
        rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem, hc]
      by_cases hq : q ∈ K
      · rw [singularCohomologyB.evalLoop_congr (γ.map m₁.continuous) (γ.map k.continuous)
          (fun t => piecewise_eq_of_mem K (⇑k) (fun _ => p (D b 0)) ((hγ t).2 hq)) x,
          singularCohomologyB.evalLoop_eq_zero_of_forall_eq (γ.map m₂.continuous)
          (fun t => (piecewise_eq_of_mem K (fun _ => p (D a 0)) (⇑k) ((hγ t).2 hq)).trans
            (piecewise_eq_of_mem K (fun _ => p (D a 0)) (⇑k) hq).symm) x]
        simp
      · rw [singularCohomologyB.evalLoop_congr (γ.map m₂.continuous) (γ.map k.continuous)
          (fun t => piecewise_eq_of_notMem K (fun _ => p (D a 0)) (⇑k) (mt (hγ t).1 hq)) x,
          singularCohomologyB.evalLoop_eq_zero_of_forall_eq (γ.map m₁.continuous)
          (fun t => (piecewise_eq_of_notMem K (⇑k) (fun _ => p (D b 0)) (mt (hγ t).1 hq)).trans
            (piecewise_eq_of_notMem K (⇑k) (fun _ => p (D b 0)) hq).symm) x]
        simp
    rw [hsum]
    refine add_mem (hfac m₁ (p (D b 0)) (fun w hw => ⟨?_, ?_⟩) x)
      (hfac m₂ (p (D a 0)) (fun w hw => ⟨?_, ?_⟩) x)
    · exact piecewise_eq_of_notMem K (⇑k) (fun _ => p (D b 0)) (mt (hin a w hw).1 hcomp)
    · exact (piecewise_eq_of_mem K (⇑k) (fun _ => p (D b 0)) ((hin b w hw).2 hb)).trans (hkb w hw)
    · exact (piecewise_eq_of_notMem K (fun _ => p (D a 0)) (⇑k) (mt (hin a w hw).1 hcomp)).trans
        (hka w hw)
    · exact piecewise_eq_of_mem K (fun _ => p (D a 0)) (⇑k) ((hin b w hw).2 hb)

/-- **Every class of the surface comes from the pinched surface.** -/
theorem surjective_map_pinch (S : ParametrizedSurface) {a b : S.index} (hab : a ≠ b) :
    Surjective (singularCohomologyB.map ℝ ℝ 1 (S.pinch a b)) := by
  obtain ⟨D, hD, hDe, hDd⟩ := exists_extendedDiscs S
  have : LocallyPathConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact surjective_map_of_caps S hab hD hDe hDd (.id _) IsQuotientMap.id (fun _ _ _ h => h) _
    fun m c hm => ⟨⟨Quot.lift m fun u v huv => (hm u huv.1).trans (hm v huv.2).symm,
      continuous_quot_lift _ m.continuous⟩, rfl⟩

namespace Gluing

variable (G : ParametrizedSurface.Gluing S a b T)

/-- **The handle between a surface and the glued surface carries either Lagrangian subspace to
the other**: this holds for the maps of the two surfaces into any space that maps to the pinched
surface, surjectively on first cohomology, compatibly up to homotopy. -/
theorem carried_lagrangian_eq {X : Type} [TopologicalSpace X] (r : C(X, S.Pinched a b))
    (i : C(S.surface.carrier, X)) (o : C(T.surface.carrier, X))
    (hi : (r.comp i).Homotopic (S.pinch a b)) (ho : (r.comp o).Homotopic G.collapse)
    (hr : Surjective (singularCohomologyB.map ℝ ℝ 1 r)) :
    (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 i)).map (singularCohomologyB.map ℝ ℝ 1 o) =
        T.lagrangian ∧
      (T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 o)).map
          (singularCohomologyB.map ℝ ℝ 1 i) = S.lagrangian := by
  have ei : ∀ y, singularCohomologyB.map ℝ ℝ 1 i (singularCohomologyB.map ℝ ℝ 1 r y) =
      singularCohomologyB.map ℝ ℝ 1 (S.pinch a b) y := fun y => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hi]
  have eo : ∀ y, singularCohomologyB.map ℝ ℝ 1 o (singularCohomologyB.map ℝ ℝ 1 r y) =
      singularCohomologyB.map ℝ ℝ 1 G.collapse y := fun y => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ho]
  rw [G.lagrangian_eq]
  constructor
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨y, rfl⟩ := hr c
      refine ⟨y, ?_, (eo y).symm⟩
      show singularCohomologyB.map ℝ ℝ 1 (S.pinch a b) y ∈ S.lagrangian
      rw [← ei y]
      exact hc
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, show _ ∈ S.lagrangian from (ei y).symm ▸ hy, eo y⟩
  · refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨y, rfl⟩ := hr c
      obtain ⟨y', hy', h⟩ := hc
      obtain rfl : y' = y := injective_map_collapse G (h.trans (eo y))
      rw [ei]
      exact hy'
    · obtain ⟨y, rfl⟩ := surjective_map_pinch S G.ne x
      exact ⟨_, ⟨y, hx, (eo y).symm⟩, ei y⟩

end Gluing

end BordismPresentation.ModularFunctor

end
