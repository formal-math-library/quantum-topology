import Canon.Topology.CoveringSpace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for covering spaces

The real line is a covering space of the circle, with infinitely many sheets; the complex plane is a
covering space of the punctured plane by the exponential map, with simply connected total space, and
the punctured plane is a covering space of itself with `n` sheets by the `n`-th power map; a
discrete space is a covering space of the point; the empty space is a covering space of every space.
The projection of a covering space is continuous, open and a local homeomorphism, its fibres are
discrete, and paths lift uniquely; a simply connected covering space has the universal property, and
the exponential covering is in this way the universal covering space of the punctured plane.  A map
is the projection of a covering space exactly when every point of the base has an open neighbourhood
whose preimage is a union of pairwise disjoint open sets, each mapped homeomorphically onto the
neighbourhood: the definition by sheets.  The square map of the line and the inclusion of an open
interval in the line are not projections of covering spaces; the second is a local homeomorphism, so
that the covering condition cannot be weakened to that.
-/

namespace CoveringSpaceSanity

universe u v w

variable {B : Type u} [TopologicalSpace B]

/-- The real line as a covering space of the unit circle, by `t ↦ e ^ (i t)`. -/
noncomputable def realCircle : CoveringSpace Circle where
  Total := ℝ
  proj := Circle.exp
  isCoveringMap := Circle.isCoveringMap_exp

/-- The fibre of the real line above the point `1` of the circle is the set of the integer
multiples of `2 π`: this covering space has infinitely many sheets. -/
theorem realCircle_proj_eq_one_iff (t : ℝ) :
    realCircle.proj t = 1 ↔ ∃ n : ℤ, t = n * (2 * Real.pi) :=
  Circle.exp_eq_one

/-- The complex plane as a covering space of the punctured plane `ℂ ∖ {0}`, by the exponential
map. -/
noncomputable def complexExp : CoveringSpace {z : ℂ // z ≠ 0} where
  Total := ℂ
  proj := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  isCoveringMap := Complex.isCoveringMap_exp

/-- The fibre of the exponential covering above the point `1` of the punctured plane is the set
of the integer multiples of `2 π i`. -/
theorem complexExp_proj_eq_one_iff (z : ℂ) :
    complexExp.proj z = ⟨1, one_ne_zero⟩ ↔ ∃ n : ℤ, z = n * (2 * Real.pi * Complex.I) := by
  rw [Subtype.ext_iff]
  exact Complex.exp_eq_one_iff

/-- The total space of the exponential covering is simply connected: it is the universal covering
space of the punctured plane. -/
theorem simplyConnectedSpace_complexExp : SimplyConnectedSpace complexExp :=
  inferInstanceAs (SimplyConnectedSpace ℂ)

/-- The punctured plane as a covering space of itself by the map `z ↦ z ^ n`, for `n ≠ 0`. -/
noncomputable def complexPow (n : ℕ) (hn : n ≠ 0) : CoveringSpace {z : ℂ // z ≠ 0} where
  Total := {z : ℂ // z ≠ 0}
  proj := fun z => ⟨(z : ℂ) ^ n, pow_ne_zero n z.2⟩
  isCoveringMap := isCoveringMap_npow n (Nat.cast_ne_zero.2 hn)

/-- The exponential covering lies above each of the coverings `z ↦ z ^ n`: the map
`z ↦ exp (z / n)` is a map of covering spaces. -/
theorem complexPow_proj_exp (n : ℕ) (hn : n ≠ 0) (z : ℂ) :
    (complexPow n hn).proj ⟨Complex.exp (z / n), Complex.exp_ne_zero _⟩ = complexExp.proj z := by
  apply Subtype.ext
  show Complex.exp (z / n) ^ n = Complex.exp z
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ z (Nat.cast_ne_zero.2 hn)]

/-- The covering `z ↦ z ^ n` has `n` sheets: its fibre above `1` is the set of the `n`-th roots
of unity. -/
theorem card_complexPow_fibre (n : ℕ) (hn : n ≠ 0) :
    Nat.card ((complexPow n hn).proj ⁻¹' {⟨1, one_ne_zero⟩}) = n := by
  have : NeZero n := ⟨hn⟩
  let f : {z : ℂ // z ≠ 0} → ℂˣ := fun w => Units.mk0 w.1 w.2
  have e : ((complexPow n hn).proj ⁻¹' {⟨1, one_ne_zero⟩}) ≃ rootsOfUnity n ℂ :=
    { toFun := fun z => ⟨f z.1, by
        rw [mem_rootsOfUnity]
        apply Units.ext
        have h : (complexPow n hn).proj z.1 = ⟨1, one_ne_zero⟩ := z.2
        exact congrArg Subtype.val h⟩
      invFun := fun u => ⟨(⟨((u : ℂˣ) : ℂ), Units.ne_zero _⟩ : {z : ℂ // z ≠ 0}), by
        have h := congrArg Units.val ((mem_rootsOfUnity _ _).1 u.2)
        show (complexPow n hn).proj _ = _
        apply Subtype.ext
        show ((u : ℂˣ) : ℂ) ^ n = 1
        simpa using h⟩
      left_inv := fun z => rfl
      right_inv := fun u => by ext; rfl }
  rw [Nat.card_congr e, Complex.card_rootsOfUnity]

/-- The two points `true` and `false` as a covering space of the one-point space. -/
def twoPoints : CoveringSpace Unit where
  Total := Bool
  proj := fun _ => ()
  isCoveringMap := IsCoveringMap.of_discreteTopology _

/-- The fibre of `twoPoints` is the whole total space: it has two sheets. -/
theorem twoPoints_fibre : twoPoints.proj ⁻¹' {()} = Set.univ :=
  Set.eq_univ_of_forall fun _ => rfl

/-- The projection is not required to be onto: the empty space is a covering space of every
space. -/
theorem exists_isEmpty (B : Type u) [TopologicalSpace B] :
    ∃ E : CoveringSpace.{u, 0} B, IsEmpty E :=
  ⟨{ Total := Empty, proj := Empty.elim, isCoveringMap := IsCoveringMap.of_isEmpty _ },
    inferInstanceAs (IsEmpty Empty)⟩

/-- The projection of a covering space is continuous. -/
theorem continuous_proj (E : CoveringSpace.{u, v} B) : Continuous E.proj :=
  E.isCoveringMap.continuous

/-- The projection of a covering space is an open map. -/
theorem isOpenMap_proj (E : CoveringSpace.{u, v} B) : IsOpenMap E.proj :=
  E.isCoveringMap.isOpenMap

/-- The projection of a covering space is a local homeomorphism. -/
theorem isLocalHomeomorph_proj (E : CoveringSpace.{u, v} B) : IsLocalHomeomorph E.proj :=
  E.isCoveringMap.isLocalHomeomorph

/-- The fibres of a covering space are discrete. -/
theorem discreteTopology_fibre (E : CoveringSpace.{u, v} B) (b : B) :
    DiscreteTopology (E.proj ⁻¹' {b}) :=
  (E.isCoveringMap b).1

/-- **Path lifting.**  Every path of the base lifts to the covering space, from any point above
its origin. -/
theorem exists_path_lift (E : CoveringSpace.{u, v} B) (γ : C(unitInterval, B)) (e : E)
    (he : E.proj e = γ 0) :
    ∃ Γ : C(unitInterval, E), Γ 0 = e ∧ ∀ t, E.proj (Γ t) = γ t := by
  obtain ⟨Γ, hΓ, hΓ0⟩ := E.isCoveringMap.exists_path_lifts γ e he.symm
  exact ⟨Γ, hΓ0, fun t => congrFun hΓ t⟩

/-- **Uniqueness of lifts.**  Two paths of a covering space above the same path of the base that
start at the same point are equal. -/
theorem path_lift_unique (E : CoveringSpace.{u, v} B) (Γ Γ' : C(unitInterval, E))
    (h : ∀ t, E.proj (Γ t) = E.proj (Γ' t)) (h0 : Γ 0 = Γ' 0) : Γ = Γ' :=
  DFunLike.coe_injective
    (E.isCoveringMap.eq_of_comp_eq Γ.continuous Γ'.continuous (funext h) 0 h0)

/-- **The universal property of a simply connected covering space.**  Let `U` be a covering space
of `B` whose total space is simply connected and locally path connected, and `x` a point of `U`.
For every covering space `E` of `B` and every point `e` of `E` above the same point of `B` as
`x`, exactly one map of covering spaces from `U` to `E`, a continuous map that commutes with the
projections, sends `x` to `e`. -/
theorem existsUnique_map_of_simplyConnected (U : CoveringSpace.{u, v} B)
    (E : CoveringSpace.{u, w} B) [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (x : U)
    (e : E) (h : E.proj e = U.proj x) :
    ∃! F : C(U, E), F x = e ∧ ∀ y, E.proj (F y) = U.proj y := by
  have key := E.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨U.proj, U.isCoveringMap.continuous⟩ x e h
  simpa [funext_iff] using key

/-- The exponential covering is the universal covering space of the punctured plane: for every
covering space `E` of the punctured plane and every point `e` of `E` above `1`, exactly one map
of covering spaces from the complex plane to `E` sends `0` to `e`. -/
theorem existsUnique_map_complexExp (E : CoveringSpace.{0, w} {z : ℂ // z ≠ 0}) (e : E)
    (h : E.proj e = ⟨1, one_ne_zero⟩) :
    ∃! F : C(complexExp, E), F (0 : ℂ) = e ∧ ∀ z, E.proj (F z) = complexExp.proj z := by
  have : SimplyConnectedSpace complexExp := simplyConnectedSpace_complexExp
  have : LocallyPathConnectedSpace complexExp := inferInstanceAs (LocallyPathConnectedSpace ℂ)
  exact existsUnique_map_of_simplyConnected complexExp E (0 : ℂ) e
    (h.trans (Subtype.ext Complex.exp_zero.symm))

/-- A map is a covering map in the sense of Mathlib exactly when it is, up to a homeomorphism of
its domain, the projection of a covering space. -/
theorem isCoveringMap_iff {X : Type v} [TopologicalSpace X] (p : X → B) :
    IsCoveringMap p ↔ ∃ (E : CoveringSpace.{u, v} B) (e : X ≃ₜ E), ∀ x, E.proj (e x) = p x := by
  constructor
  · intro h
    exact ⟨{ Total := X, proj := p, isCoveringMap := h }, Homeomorph.refl X, fun _ => rfl⟩
  · rintro ⟨E, e, h⟩
    have : p = E.proj ∘ e := funext fun x => (h x).symm
    rw [this]
    exact E.isCoveringMap.comp_homeomorph e

/-- **The definition by sheets.**  A map `p : X → B` is, up to a homeomorphism of its domain, the
projection of a covering space exactly when every point of `B` has an open neighbourhood `U`
whose preimage is the union of a family of pairwise disjoint open sets, each of which `p` maps
homeomorphically onto `U`. -/
theorem exists_homeomorph_iff_sheets {X : Type v} [TopologicalSpace X] (p : X → B) :
    (∃ (E : CoveringSpace.{u, v} B) (e : X ≃ₜ E), ∀ x, E.proj (e x) = p x) ↔
      ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧
        ∃ (ι : Type v) (V : ι → Set X), (∀ i, IsOpen (V i)) ∧
          (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧ p ⁻¹' U = ⋃ i, V i ∧
          ∀ i, ∃ h : V i ≃ₜ U, ∀ x, (h x : B) = p x := by
  rw [← isCoveringMap_iff]
  constructor
  · intro hp b
    obtain ⟨hd, U, hbU, hU, hpU, H, hH⟩ := hp b
    refine ⟨U, hbU, hU, p ⁻¹' {b}, fun i => {x | ∃ hx : p x ∈ U, (H ⟨x, hx⟩).2 = i},
      fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_⟩
    · have himg : {x | ∃ hx : p x ∈ U, (H ⟨x, hx⟩).2 = i} =
          Subtype.val '' (H ⁻¹' (Set.univ ×ˢ {i})) := by
        ext x
        constructor
        · rintro ⟨hx, h⟩
          exact ⟨⟨x, hx⟩, ⟨trivial, h⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, ⟨-, h⟩, rfl⟩
          exact ⟨hy, h⟩
      beta_reduce
      rw [himg]
      exact hpU.isOpenMap_subtype_val _
        ((isOpen_univ.prod (isOpen_discrete {i})).preimage H.continuous)
    · rw [Set.disjoint_left]
      rintro x ⟨hx, h1⟩ ⟨hx', h2⟩
      exact hij (h1.symm.trans h2)
    · ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hx => ⟨(H ⟨x, hx⟩).2, hx, rfl⟩, fun ⟨i, hx, _⟩ => hx⟩
    · have hmem : ∀ u : U, ((H.symm (u, i) : p ⁻¹' U) : X) ∈
          {x | ∃ hx : p x ∈ U, (H ⟨x, hx⟩).2 = i} := fun u =>
        ⟨(H.symm (u, i)).2, by simp⟩
      refine ⟨{ toFun := fun x => ⟨p x, x.2.fst⟩
                invFun := fun u => ⟨(H.symm (u, i) : p ⁻¹' U), hmem u⟩
                left_inv := ?_
                right_inv := ?_
                continuous_toFun := (hp.continuous.comp continuous_subtype_val).subtype_mk _
                continuous_invFun := (continuous_subtype_val.comp
                  (H.symm.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _ },
        fun x => rfl⟩
      · rintro ⟨x, hx, hxi⟩
        apply Subtype.ext
        have : H ⟨x, hx⟩ = (⟨p x, hx⟩, i) := Prod.ext (Subtype.ext (hH _)) hxi
        simp [← this]
      · intro u
        apply Subtype.ext
        have := hH (H.symm (u, i))
        simpa using this.symm
  · intro h b
    obtain ⟨U, hbU, hU, ι, V, hV, hdisj, hpre, hh⟩ := h b
    choose φ hφ using hh
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    suffices hc : IsEvenlyCovered p b ι from hc.to_isEvenlyCovered_preimage
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact IsEvenlyCovered.of_preimage_eq_empty ι (hU.mem_nhds hbU) (by rw [hpre]; simp)
    · have : Nonempty ι := ⟨i₀⟩
      have : Nonempty (B → X) := ⟨fun _ => ((φ i₀).symm ⟨b, hbU⟩ : V i₀)⟩
      have hval : ∀ (i : ι) (W : Set B), p ⁻¹' W ∩ V i =
          Subtype.val '' ((φ i) ⁻¹' (Subtype.val ⁻¹' W)) := by
        intro i W
        ext x
        constructor
        · rintro ⟨hxW, hxV⟩
          exact ⟨⟨x, hxV⟩, by simpa [hφ] using hxW, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨by simpa [hφ] using hy, y.2⟩
      have open_iff : ∀ (i : ι) {W : Set B}, W ⊆ U → (IsOpen W ↔ IsOpen (p ⁻¹' W ∩ V i)) := by
        intro i W hW
        rw [hval, ← (hV i).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
          (φ i).isOpen_preimage]
        exact hU.isOpenEmbedding_subtypeVal.isOpen_iff_preimage_isOpen (by simpa using hW)
      have inj : ∀ i, (V i).InjOn p := by
        intro i x hx y hy hxy
        have : φ i ⟨x, hx⟩ = φ i ⟨y, hy⟩ := Subtype.ext (by rw [hφ, hφ]; exact hxy)
        exact congrArg Subtype.val ((φ i).injective this)
      have surj : ∀ i, (V i).SurjOn p U := by
        intro i u hu
        exact ⟨((φ i).symm ⟨u, hu⟩ : V i), ((φ i).symm ⟨u, hu⟩).2, by
          rw [← hφ]; simp⟩
      have disj : Pairwise (Function.onFun Disjoint V) := fun i j hij => hdisj i j hij
      exact IsEvenlyCovered.of_trivialization
        (t := hU.trivializationDiscrete V U open_iff inj surj disj hpre.subset) hbU

/-- The square map of the real line is not the projection of a covering space: it is not open. -/
theorem not_exists_sq :
    ¬ ∃ (E : CoveringSpace.{0, 0} ℝ) (e : ℝ ≃ₜ E), ∀ x, E.proj (e x) = x ^ 2 := by
  rintro ⟨E, e, h⟩
  have hopen : IsOpen (Set.range fun x : ℝ => x ^ 2) := by
    have : (fun x : ℝ => x ^ 2) = E.proj ∘ e := funext fun x => (h x).symm
    rw [this]
    exact (E.isCoveringMap.isOpenMap.comp e.isOpenMap).isOpen_range
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 ⟨0, by norm_num⟩
  obtain ⟨x, hx⟩ := hball (show (-(ε / 2) : ℝ) ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith)
  have h1 : x ^ 2 = -(ε / 2) := hx
  nlinarith [sq_nonneg x]

/-- The inclusion of the open interval `(0, 1)` in the real line, a local homeomorphism, is not
the projection of a covering space: the path from `1 / 2` to `3 / 2` does not lift. -/
theorem not_exists_Ioo :
    ¬ ∃ (E : CoveringSpace.{0, 0} ℝ) (e : Set.Ioo (0 : ℝ) 1 ≃ₜ E), ∀ x, E.proj (e x) = x := by
  rintro ⟨E, e, h⟩
  let γ : C(unitInterval, ℝ) := ⟨fun t => 1 / 2 + t, by fun_prop⟩
  obtain ⟨Γ, -, hΓ⟩ := exists_path_lift E γ (e ⟨1 / 2, by norm_num, by norm_num⟩)
    (by rw [h]; simp [γ])
  have h1 := hΓ 1
  rw [← e.apply_symm_apply (Γ 1), h] at h1
  have h2 := (e.symm (Γ 1)).2.2
  rw [h1] at h2
  norm_num [γ] at h2

end CoveringSpaceSanity
