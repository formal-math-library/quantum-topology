/-
Tests of link cobordisms and isotopies over a disc.
-/
import Canon.Published3.Knot.CobordismOverDisc
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Links3.Knot.SurfaceOfCobordism

/-!
# Tests of `Published3.IsSupportedOver` and `Published3.IsIsotopicOver`

* The product of a link with the interval is supported over every disc; the birth of the unit circle
  is supported over the disc of radius `r` about `0` if and only if `r > 1`.
* Over the outside of the disc the two links agree, and a cobordism supported over two disjoint
  discs is a product.
* Isotopy over a disc is reflexive and transitive, changes nothing over the outside of the disc and
  keeps the cobordisms supported over it; the isotopy stays in `ℝ³ × [0, 1]`.
* Example: two different discs bounded by the unit circle are isotopic over the disc of radius `1`.
-/

namespace Published3

namespace CobordismOverDiscSanity

open scoped Manifold ContDiff

variable {n n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S S' S'' : Knot.SurfaceInFourSpace L₀ L₁} {c c' : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}

/-! ### Cobordisms over a disc -/

/-- Example. The product of a link with the interval is supported over every disc. -/
theorem isSupportedOver_product
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (S : Knot.SurfaceInFourSpace L L) (hS : S.surface = L.carrier ×ˢ Set.Icc (0 : ℝ) 1) (hr : 0 < r) :
    IsSupportedOver S c r :=
  ⟨r / 2, by linarith, by linarith, fun x _ t ht => by
    rw [hS]
    exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩⟩

/-- Value. A disc that ends in the unit circle and lies over the unit disc is supported over the
disc of radius `r` about `0` if and only if `r > 1`. -/
theorem isSupportedOver_birth_iff (S : Knot.SurfaceInFourSpace (Knot.unlink 0) Knot.unknot)
    (hS : ∀ x t, (x, t) ∈ S.surface → x 0 ^ 2 + x 1 ^ 2 ≤ 1) :
    IsSupportedOver S 0 r ↔ 1 < r := by
  have hd : ∀ x, dist (Diagram.vertProj x) 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    rw [dist_zero_right, EuclideanSpace.norm_sq_eq]
    simp [Diagram.vertProj]
  have h0 : ∀ x, x ∉ (Knot.unlink 0).carrier := fun x h => (Set.mem_iUnion.1 h).choose.elim0
  constructor
  · rintro ⟨s, h, hs, H⟩
    by_contra hr
    have h1 : dist (Diagram.vertProj (Knot.unknot 0 0)) 0 ^ 2 = 1 := by
      rw [hd]
      show Real.cos 0 ^ 2 + Real.sin 0 ^ 2 = 1
      simp
    refine h0 _ ((H (Knot.unknot 0 0) ?_ 1 ⟨zero_le_one, le_rfl⟩).1 ((S.top _).2
      (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)))
    nlinarith [dist_nonneg (x := Diagram.vertProj (Knot.unknot 0 0)) (y := 0)]
  · intro hr
    refine ⟨(1 + r) / 2, by linarith, by linarith, fun x hx t _ => ⟨fun h => ?_, fun h => (h0 x h).elim⟩⟩
    have h1 := hS x t h
    rw [← hd] at h1
    nlinarith

/-- Example. Such a disc exists, and it is no product. -/
theorem exists_birth : ∃ S : Knot.SurfaceInFourSpace (Knot.unlink 0) Knot.unknot,
    IsSupportedOver S 0 2 ∧ ¬ IsSupportedOver S 0 1 := by
  obtain ⟨S, hS, -⟩ := SurfaceOfCobordism.exists_surface_birth
  have h := fun r => isSupportedOver_birth_iff (r := r) S fun x t hx => (hS x t hx).1
  exact ⟨S, (h 2).2 one_lt_two, fun h' => lt_irrefl _ ((h 1).1 h')⟩

/-- Property. A cobordism supported over a disc is supported over every larger disc. -/
theorem isSupportedOver_mono (h : IsSupportedOver S c r) (hr : r ≤ r') : IsSupportedOver S c r' :=
  let ⟨s, h0, hs, H⟩ := h
  ⟨s, h0, hs.trans_le hr, H⟩

/-- Property. Over the outside of the disc the two links agree. -/
theorem isSupportedOver_mem_iff (h : IsSupportedOver S c r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : r ≤ dist (Diagram.vertProj x) c) : x ∈ L₀.carrier ↔ x ∈ L₁.carrier := by
  obtain ⟨s, -, hs, H⟩ := h
  rw [← H x (hs.le.trans hx) 1 ⟨zero_le_one, le_rfl⟩, S.top]

/-- Property. A cobordism supported over two disjoint discs is a product. -/
theorem isSupportedOver_eq_product (h : IsSupportedOver S c r) (h' : IsSupportedOver S c' r')
    (hc : r + r' ≤ dist c c') : S.surface = L₀.carrier ×ˢ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨s, -, hs, H⟩ := h
  obtain ⟨s', -, hs', H'⟩ := h'
  ext ⟨x, t⟩
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x, t) ∈ S.surface ↔ x ∈ L₀.carrier := fun t ht => by
    rcases le_or_gt s (dist (Diagram.vertProj x) c) with hx | hx
    · exact H x hx t ht
    · refine H' x ?_ t ht
      have := dist_triangle_left c c' (Diagram.vertProj x)
      linarith
  exact ⟨fun hx => ⟨(key t (S.subset_slab hx)).1 hx, S.subset_slab hx⟩, fun hx => (key t hx.2).2 hx.1⟩

/-! ### Isotopies over a disc -/

/-- Property. Every cobordism is isotopic to itself over every disc. -/
theorem isIsotopicOver_refl (S : Knot.SurfaceInFourSpace L₀ L₁) (hr : 0 < r) :
    IsIsotopicOver S S c r :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
    ⟨r / 2, by linarith, by linarith, fun _ _ _ _ => rfl⟩, Set.image_id _, fun _ _ h => h⟩

/-- Property. Isotopy over a disc is transitive. -/
theorem isIsotopicOver_trans (h : IsIsotopicOver S S' c r) (h' : IsIsotopicOver S' S'' c r) :
    IsIsotopicOver S S'' c r := by
  obtain ⟨ψ, hψ, h0, he, ⟨s, hs0, hs, hf⟩, hS, hφ⟩ := h
  obtain ⟨ψ', hψ', h0', he', ⟨s', hs0', hs', hf'⟩, hS', hφ'⟩ := h'
  refine ⟨fun u => (ψ u).trans (ψ' u), ?_, fun p => ?_, fun u x => ?_,
    ⟨max s s', lt_max_of_lt_left hs0, max_lt hs hs', fun u x t hx => ?_⟩, ?_, fun U φ h => ?_⟩
  · exact hψ'.comp (contDiff_fst.prodMk hψ)
  · show ψ' 0 (ψ 0 p) = p
    rw [h0, h0']
  · show ψ' u (ψ u (x, 0)) = (x, 0) ∧ ψ' u (ψ u (x, 1)) = (x, 1)
    rw [(he u x).1, (he u x).2]
    exact he' u x
  · show ψ' u (ψ u (x, t)) = (x, t)
    rw [hf u x t ((le_max_left _ _).trans hx), hf' u x t ((le_max_right _ _).trans hx)]
  · show (ψ' 1 ∘ ψ 1) '' S.surface = S''.surface
    rw [Set.image_comp, hS, hS']
  · exact hφ' U _ (hφ U φ h)

/-- Property. The isotopy stays in the slab: a continuous family of bijections of `ℝ³ × ℝ` that map
`ℝ³ × [0, 1]` onto itself carries the one cobordism onto the other. -/
theorem isIsotopicOver_exists_in_slab (h : IsIsotopicOver S S' c r) :
    ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ (EuclideanSpace ℝ (Fin 3) × ℝ),
      (Continuous fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧ ψ 0 = Equiv.refl _ ∧
        (∀ u p, (ψ u p).2 ∈ Set.Icc (0 : ℝ) 1 ↔ p.2 ∈ Set.Icc (0 : ℝ) 1) ∧
          ψ 1 '' S.surface = S'.surface := by
  obtain ⟨ψ, hψ, h0, he, -, hS, -⟩ := h
  refine ⟨fun u => (ψ u).toEquiv, hψ.continuous, Equiv.ext h0, fun u p => ?_, hS⟩
  have hc : Continuous fun u => (ψ u p).2 :=
    continuous_snd.comp (hψ.continuous.comp (continuous_id.prodMk continuous_const))
  -- a point that is not at the height `a` never comes there
  have key : ∀ a : ℝ, a = 0 ∨ a = 1 → (p.2 < a ↔ (ψ u p).2 < a) ∧ (a < p.2 ↔ a < (ψ u p).2) := by
    intro a ha
    have hfix : ∀ v x, ψ v (x, a) = (x, a) := by
      rcases ha with rfl | rfl
      exacts [fun v x => (he v x).1, fun v x => (he v x).2]
    rcases eq_or_ne p.2 a with hp | hp
    · have : ψ u p = p := by
        rw [show p = (p.1, a) from Prod.ext rfl hp]
        exact hfix u _
      simp [this]
    have hne : ∀ v, (ψ v p).2 ≠ a := fun v hv => hp (by
      have h1 : ψ v p = ψ v ((ψ v p).1, a) := by
        rw [hfix]
        exact Prod.ext rfl hv
      exact (congrArg Prod.snd ((ψ v).injective h1)).trans rfl)
    have h0' : (ψ 0 p).2 = p.2 := by rw [h0]
    constructor
    · constructor <;> intro h <;> by_contra h'
      · obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, by rw [h0']; exact h.le⟩
          ⟨u, not_lt.1 h'⟩
        exact hne v hv
      · obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨u, h.le⟩
          ⟨0, by rw [h0']; exact not_lt.1 h'⟩
        exact hne v hv
    · constructor <;> intro h <;> by_contra h'
      · obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨u, not_lt.1 h'⟩
          ⟨0, by rw [h0']; exact h.le⟩
        exact hne v hv
      · obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, by rw [h0']; exact not_lt.1 h'⟩
          ⟨u, h.le⟩
        exact hne v hv
  show (ψ u p).2 ∈ Set.Icc (0 : ℝ) 1 ↔ _
  rw [Set.mem_Icc, Set.mem_Icc, ← not_lt, ← not_lt, ← (key 0 (Or.inl rfl)).1, ← (key 1 (Or.inr rfl)).2,
    not_lt, not_lt]

/-- Property. Over the outside of the disc isotopic cobordisms agree. -/
theorem isIsotopicOver_mem_iff (h : IsIsotopicOver S S' c r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : r ≤ dist (Diagram.vertProj x) c) (t : ℝ) : (x, t) ∈ S.surface ↔ (x, t) ∈ S'.surface := by
  obtain ⟨ψ, -, -, -, ⟨s, -, hs, hf⟩, hS, -⟩ := h
  have h1 := hf 1 x t (hs.le.trans hx)
  rw [← hS]
  conv_rhs => rw [← h1]
  exact ((ψ 1).injective.mem_set_image).symm

/-- Property. An isotopy over a disc keeps the cobordisms supported over that disc. -/
theorem isSupportedOver_of_isIsotopicOver (h : IsSupportedOver S c r) (h' : IsIsotopicOver S S' c r) :
    IsSupportedOver S' c r := by
  obtain ⟨s, hs0, hs, H⟩ := h
  obtain ⟨ψ, -, -, -, ⟨s', -, hs', hf⟩, hS, -⟩ := h'
  refine ⟨max s s', lt_max_of_lt_left hs0, max_lt hs hs', fun x hx t ht => ?_⟩
  rw [← H x ((le_max_left _ _).trans hx) t ht, ← hS]
  conv_lhs => rw [← hf 1 x t ((le_max_right _ _).trans hx)]
  exact (ψ 1).injective.mem_set_image

/-- Example. Two different discs that end in the unit circle are isotopic over the disc of radius
`1`: the middle of the one is lifted. -/
theorem exists_isIsotopicOver_ne : ∃ S S' : Knot.SurfaceInFourSpace (Knot.unlink 0) Knot.unknot,
    S.surface ≠ S'.surface ∧ IsIsotopicOver S S' 0 1 := by
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    Real.smoothTransition (1 - 4 * (x 0 ^ 2 + x 1 ^ 2)) with hχ
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχe : ∀ x (a : ℝ), χ (x + a • e) = χ x := fun x a => by simp [hχ, he]
  obtain ⟨S, S', hS, hS', hφ⟩ := SurfaceOfCobordism.exists_surface_shear Knot.capCobordism e χ hχs hχe
  have hψ := SurfaceOfCobordism.shear_apply e χ hχs hχe
  refine ⟨S, S', fun h => ?_, fun u => SurfaceOfCobordism.shear e χ hχs hχe u, ?_, fun p => ?_,
    fun u x => ⟨?_, ?_⟩, ⟨1 / 2, by norm_num, by norm_num, fun u x t hx => ?_⟩, hS', hφ⟩
  · have h0 : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ S.surface := by
      rw [hS]
      refine ⟨⟨by simp, ?_⟩, by norm_num, by norm_num⟩
      show (0 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (0 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
        Knot.capProfile (1 / 2)
      rw [Knot.capProfile_of_le (by norm_num)]
      simp
    have h1 := hS'.subset ⟨_, h0, rfl⟩
    rw [← h, hS, hψ] at h1
    have h2 : (0 + (1 * (1 / 2 * (1 - 1 / 2)) * χ 0) • e : EuclideanSpace ℝ (Fin 3)) 2 = 0 := h1.1.1
    simp [he, hχ] at h2
    norm_num at h2
  · have : (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        SurfaceOfCobordism.shear e χ hχs hχe p.1 p.2) =
        fun p => (p.2.1 + (p.1 * (p.2.2 * (1 - p.2.2)) * χ p.2.1) • e, p.2.2) := rfl
    rw [this]
    fun_prop
  · rw [hψ]
    simp
  · rw [hψ]
    simp
  · rw [hψ]
    simp
  · have hd : dist (Diagram.vertProj x) 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [dist_zero_right, EuclideanSpace.norm_sq_eq]
      simp [Diagram.vertProj]
    have h0 : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by rw [← hd]; nlinarith)
    rw [hψ]
    simp [h0]

end CobordismOverDiscSanity

end Published3
