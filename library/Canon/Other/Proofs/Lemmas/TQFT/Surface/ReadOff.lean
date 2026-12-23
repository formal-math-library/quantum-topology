import Canon.Other.Proofs.Lemmas.TQFT.Surface.CutHalves
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelShape

/-!
# Composites read off two critical points

For a bordism with few circles at its ends a Morse function with two critical points, a few facts
about its extrema and its sublevel decide which two models are composed.

## Main results

* `exists_mul_mul`, `exists_comul_comul`: three circles against one, without extrema;
* `exists_unit_mul`, `exists_comul_counit`: one circle against one, with one minimum or maximum;
* `exists_mul_comul`, `exists_comul_mul`: two circles against two, without extrema.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

variable {X Y : Bord 1} {W : Bordism X.manifold Y.manifold} {f : W.carrier → ℝ} {t : ℝ}

include hmodel in
/-- The two halves are models beside cylinders. -/
theorem Halves.isModelHom (H : Halves W f t) :
    IsModelHom (Bord.homMk (X := X) (Y := ⟨H.mid⟩) H.lower) ∧
      IsModelHom (Bord.homMk (X := ⟨H.mid⟩) (Y := Y) H.upper) := by
  obtain ⟨g, hg, z, hz⟩ := H.exists_lowerFun
  obtain ⟨h, hh, w, hw⟩ := H.exists_upperFun
  exact ⟨hmodel hg hz, hmodel hh hw⟩

/-- A bordism with parts reaching the outgoing end is not a disc out of a circle beside
cylinders. -/
theorem not_isBeside_discTo {r : ℕ} (h : W.PartsMeetOut) :
    ¬ IsBeside r discToHom (Bord.homMk W) := by
  rintro ⟨a, b, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩, e⟩
  have : ConnectedSpace discTo.carrier := UnknotTube.connectedSpace_collaredDisc
  obtain ⟨x⟩ := (partsMeetOut_iff_of_homMk_eq (M₁ := Bord.circle) (N₁ := 𝟙_ (Bord 1))
    (K := discTo) e).1 h
  exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x

/-- A bordism with parts reaching the incoming end is not a disc into a circle beside
cylinders. -/
theorem not_isBeside_discFrom {r : ℕ} (h : W.PartsMeetIn) :
    ¬ IsBeside r discFromHom (Bord.homMk W) := by
  rintro ⟨a, b, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩, e⟩
  have : ConnectedSpace discFrom.carrier := UnknotTube.connectedSpace_collaredDisc
  obtain ⟨x⟩ := (partsMeetIn_iff_of_homMk_eq (M₁ := 𝟙_ (Bord 1)) (N₁ := Bord.circle)
    (K := discFrom) e).1 h
  exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x

/-- Beside cylinders, the two sides of the incoming end are in different parts: no preconnected
set meets every incoming circle. -/
theorem not_isPreconnected_of_beside {S : Set W.carrier}
    {M N : Bord 1} {g : M ⟶ N} (hM : Nonempty M.manifold.carrier)
    (hS : IsPreconnected S) (hmeet : ∀ x, ∃ x' ∈ connectedComponent x, W.inCollar (x', 0) ∈ S)
    (a : X ⟶ Bord.circle ⊗ M) (b : Bord.circle ⊗ N ⟶ Y) (ha : IsDiffeoHom a) (hb : IsDiffeoHom b)
    (e : Bord.homMk W = a ≫ (Bord.circle ◁ g) ≫ b) : False := by
  obtain ⟨K, rfl⟩ := Bord.homMk_surjective g
  obtain ⟨φ, hφ, rfl⟩ := ha
  obtain ⟨ψ, hψ, rfl⟩ := hb
  obtain ⟨T, hT, hin, -⟩ := exists_clopen_of_homMk_eq e
  obtain ⟨m⟩ := hM
  have hside : ∀ z : (Bord.circle ⊗ M).manifold.carrier, ∃ x', W.inCollar (x', 0) ∈ S ∧
      (φ x').isLeft = z.isLeft := fun z ↦ by
    obtain ⟨x', hx', hxS⟩ := hmeet (φ.symm z)
    refine ⟨x', hxS, ?_⟩
    have hside' : IsLocallyConstant (Sum.isLeft (α := Circle) (β := M.manifold.carrier)) :=
      fun s ↦ isOpen_sum_iff.2
        ⟨(IsLocallyConstant.const true) s, (IsLocallyConstant.const false) s⟩
    have hlc : IsLocallyConstant fun x ↦ (φ x).isLeft := hside'.comp_continuous φ.continuous
    rw [hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx'
      mem_connectedComponent, φ.apply_symm_apply]
  obtain ⟨x, hxS, hx⟩ := hside (Sum.inl 1)
  obtain ⟨y, hyS, hy⟩ := hside (Sum.inr m)
  have hxT : W.inCollar (x, 0) ∈ T := (hin x).2 hx
  have : W.inCollar (y, 0) ∈ T := hS.subset_isClopen hT ⟨_, hxS, hxT⟩ hyS
  exact Bool.false_ne_true (hy.symm.trans ((hin y).1 this))

variable (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
  {z₁ z₂ : W.carrier} (hc : {z | IsCriticalPoint (collarModel 1) f z} = {z₁, z₂})
  (h₁ : f z₁ < t) (h₂ : t < f z₂)

include hf hc h₁ h₂ in
/-- The value separating the two critical values lies between the ends. -/
theorem mem_Ioo_of_criticalPoints : t ∈ Ioo (0 : ℝ) 1 :=
  ⟨((hf.criticalValue_mem_Ioo (hc.superset (mem_insert _ _))).1).trans h₁,
    h₂.trans (hf.criticalValue_mem_Ioo (hc.superset (mem_insert_of_mem _ rfl))).2⟩

include hmodel hf hc h₁ h₂ in
/-- Three circles to one without extrema: two circles merge, then the result and the third. -/
theorem exists_mul_mul (hX : componentCount X.manifold.carrier = 3)
    (hY : componentCount Y.manifold.carrier = 1)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z) :
    ∃ (a : X ⟶ Bord.circle ⊗ Bord.circle ⊗ Bord.circle) (c : Bord.circle ⊗ Bord.circle ⟶
      Bord.circle ⊗ Bord.circle) (b : Bord.circle ⟶ Y), IsDiffeoHom a ∧ IsDiffeoHom c ∧
      IsDiffeoHom b ∧
      Bord.homMk W = a ≫ (Bord.circle ◁ pantsMulHom) ≫ c ≫ pantsMulHom ≫ b := by
  have ht := mem_Ioo_of_criticalPoints hf hc h₁ h₂
  obtain ⟨H⟩ := exists_halves hf ht hc h₁ h₂
  obtain ⟨hl, hu⟩ := H.isModelHom hmodel
  have lOut := H.partsMeetOut_lower hf ht.2.le hmax
  have lIn := H.partsMeetIn_lower hf hmin
  have uOut := H.partsMeetOut_upper hf hmax
  have uIn := H.partsMeetIn_upper hf ht.1.le hmin
  obtain ⟨r, h⟩ := hl.exists_shape
  obtain ⟨s, h'⟩ := hu.exists_shape
  rw [hX] at h
  rw [hY] at h'
  rcases h with ⟨e₁, e₂, hr⟩ | ⟨e₁, e₂, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ <;>
    rcases h' with ⟨e₁', e₂', hs⟩ | ⟨e₁', e₂', hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩
  all_goals first
    | exact absurd hr (not_isBeside_discTo lOut)
    | exact absurd hr (not_isBeside_discFrom lIn)
    | exact absurd hs (not_isBeside_discTo uOut)
    | exact absurd hs (not_isBeside_discFrom uIn)
    | skip
  all_goals first | omega | skip
  obtain rfl : r = 1 := by omega
  obtain rfl : s = 0 := by omega
  obtain ⟨a, b₁, ha, hb₁, el⟩ := exists_eq_of_one hr
  obtain ⟨a₂, b, ha₂, hb, eu⟩ := exists_eq_of_zero hs
  refine ⟨a, b₁ ≫ a₂, b, ha, hb₁.comp ha₂, hb, ?_⟩
  rw [H.homMk_eq, el, eu]
  simp

include hmodel hf hc h₁ h₂ in
/-- One circle to three without extrema: the circle splits, then one of the two. -/
theorem exists_comul_comul (hX : componentCount X.manifold.carrier = 1)
    (hY : componentCount Y.manifold.carrier = 3)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z) :
    ∃ (a : X ⟶ Bord.circle) (c : Bord.circle ⊗ Bord.circle ⟶ Bord.circle ⊗ Bord.circle)
      (b : Bord.circle ⊗ Bord.circle ⊗ Bord.circle ⟶ Y), IsDiffeoHom a ∧ IsDiffeoHom c ∧
      IsDiffeoHom b ∧
      Bord.homMk W = a ≫ pantsComulHom ≫ c ≫ (Bord.circle ◁ pantsComulHom) ≫ b := by
  have ht := mem_Ioo_of_criticalPoints hf hc h₁ h₂
  obtain ⟨H⟩ := exists_halves hf ht hc h₁ h₂
  obtain ⟨hl, hu⟩ := H.isModelHom hmodel
  have lOut := H.partsMeetOut_lower hf ht.2.le hmax
  have lIn := H.partsMeetIn_lower hf hmin
  have uOut := H.partsMeetOut_upper hf hmax
  have uIn := H.partsMeetIn_upper hf ht.1.le hmin
  obtain ⟨r, h⟩ := hl.exists_shape
  obtain ⟨s, h'⟩ := hu.exists_shape
  rw [hX] at h
  rw [hY] at h'
  rcases h with ⟨e₁, e₂, hr⟩ | ⟨e₁, e₂, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ <;>
    rcases h' with ⟨e₁', e₂', hs⟩ | ⟨e₁', e₂', hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩
  all_goals first
    | exact absurd hr (not_isBeside_discTo lOut)
    | exact absurd hr (not_isBeside_discFrom lIn)
    | exact absurd hs (not_isBeside_discTo uOut)
    | exact absurd hs (not_isBeside_discFrom uIn)
    | skip
  all_goals first | omega | skip
  obtain rfl : r = 0 := by omega
  obtain rfl : s = 1 := by omega
  obtain ⟨a, b₁, ha, hb₁, el⟩ := exists_eq_of_zero hr
  obtain ⟨a₂, b, ha₂, hb, eu⟩ := exists_eq_of_one hs
  refine ⟨a, b₁ ≫ a₂, b, ha, hb₁.comp ha₂, hb, ?_⟩
  rw [H.homMk_eq, el, eu]
  simp

include hmodel hf hc h₁ h₂ in
/-- One circle to one without maxima and with a part of the sublevel missing the incoming end:
a circle is born beside the incoming one and the two merge. -/
theorem exists_unit_mul (hX : componentCount X.manifold.carrier = 1)
    (hY : componentCount Y.manifold.carrier = 1)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    {K : Set W.carrier} (hne : K.Nonempty) (hKc : IsClosed K) (hKt : K ⊆ {w | f w ≤ t})
    (hKo : ∃ U, IsOpen U ∧ K = {w | f w ≤ t} ∩ U) (hKd : Disjoint K W.inBoundary) :
    ∃ (a : X ⟶ Bord.circle ⊗ 𝟙_ (Bord 1)) (c : Bord.circle ⊗ Bord.circle ⟶
      Bord.circle ⊗ Bord.circle) (b : Bord.circle ⟶ Y), IsDiffeoHom a ∧ IsDiffeoHom c ∧
      IsDiffeoHom b ∧
      Bord.homMk W = a ≫ (Bord.circle ◁ discFromHom) ≫ c ≫ pantsMulHom ≫ b := by
  have ht := mem_Ioo_of_criticalPoints hf hc h₁ h₂
  obtain ⟨H⟩ := exists_halves hf ht hc h₁ h₂
  obtain ⟨hl, hu⟩ := H.isModelHom hmodel
  have lOut := H.partsMeetOut_lower hf ht.2.le hmax
  have uOut := H.partsMeetOut_upper hf hmax
  have lIn : ¬ H.lower.PartsMeetIn := fun h ↦ by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨q, rfl⟩ : w ∈ range H.lowerVal := H.range_lowerVal.superset (hKt hw)
    obtain ⟨U, hU, rfl⟩ := hKo
    have e : H.lowerVal ⁻¹' ({w | f w ≤ t} ∩ U) = H.lowerVal ⁻¹' U := by
      rw [preimage_inter, ← H.range_lowerVal, preimage_range, univ_inter]
    obtain ⟨x, hx⟩ := h (H.lowerVal ⁻¹' ({w | f w ≤ t} ∩ U))
      ⟨hKc.preimage H.isEmbedding_lowerVal.continuous,
        e ▸ hU.preimage H.isEmbedding_lowerVal.continuous⟩ ⟨q, hw⟩
    exact disjoint_left.1 hKd hx ⟨x, (H.lowerVal_inCollar x).symm⟩
  obtain ⟨r, h⟩ := hl.exists_shape
  obtain ⟨s, h'⟩ := hu.exists_shape
  rw [hX] at h
  rw [hY] at h'
  rcases h with ⟨e₁, e₂, hr⟩ | ⟨e₁, e₂, hr⟩ | ⟨-, -, hr⟩ | ⟨e₁, e₂, hr⟩ <;>
    rcases h' with ⟨e₁', e₂', hs⟩ | ⟨e₁', e₂', hs⟩ | ⟨-, -, hs⟩ | ⟨e₁', e₂', hs⟩
  all_goals first
    | exact absurd hr (not_isBeside_discTo lOut)
    | exact absurd hs (not_isBeside_discTo uOut)
    | skip
  all_goals first | omega | skip
  · obtain rfl : r = 0 := by omega
    obtain ⟨a, b, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩, e⟩ := hr
    have : ConnectedSpace pantsComul.carrier := Manifold.PantsDomain.connectedSpace_surface
    exact absurd ((partsMeetIn_iff_of_homMk_eq (M₁ := Bord.circle) (K := pantsComul) e).2
      ⟨(1 : Circle)⟩) lIn
  obtain rfl : r = 1 := by omega
  obtain rfl : s = 0 := by omega
  obtain ⟨a, b₁, ha, hb₁, el⟩ := exists_eq_of_one hr
  obtain ⟨a₂, b, ha₂, hb, eu⟩ := exists_eq_of_zero hs
  refine ⟨a, b₁ ≫ a₂, b, ha, hb₁.comp ha₂, hb, ?_⟩
  rw [H.homMk_eq, el, eu]
  simp

include hmodel hf hc h₁ h₂ in
/-- One circle to one without minima and with a part of the superlevel missing the outgoing end:
the circle splits and one of the two dies. -/
theorem exists_comul_counit (hX : componentCount X.manifold.carrier = 1)
    (hY : componentCount Y.manifold.carrier = 1)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z)
    {K : Set W.carrier} (hne : K.Nonempty) (hKc : IsClosed K) (hKt : K ⊆ {w | t ≤ f w})
    (hKo : ∃ U, IsOpen U ∧ K = {w | t ≤ f w} ∩ U) (hKd : Disjoint K W.outBoundary) :
    ∃ (a : X ⟶ Bord.circle) (c : Bord.circle ⊗ Bord.circle ⟶ Bord.circle ⊗ Bord.circle)
      (b : Bord.circle ⊗ 𝟙_ (Bord 1) ⟶ Y), IsDiffeoHom a ∧ IsDiffeoHom c ∧ IsDiffeoHom b ∧
      Bord.homMk W = a ≫ pantsComulHom ≫ c ≫ (Bord.circle ◁ discToHom) ≫ b := by
  have ht := mem_Ioo_of_criticalPoints hf hc h₁ h₂
  obtain ⟨H⟩ := exists_halves hf ht hc h₁ h₂
  obtain ⟨hl, hu⟩ := H.isModelHom hmodel
  have lIn := H.partsMeetIn_lower hf hmin
  have uIn := H.partsMeetIn_upper hf ht.1.le hmin
  have uOut : ¬ H.upper.PartsMeetOut := fun h ↦ by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨q, rfl⟩ : w ∈ range H.upperVal := H.range_upperVal.superset (hKt hw)
    obtain ⟨U, hU, rfl⟩ := hKo
    have e : H.upperVal ⁻¹' ({w | t ≤ f w} ∩ U) = H.upperVal ⁻¹' U := by
      rw [preimage_inter, ← H.range_upperVal, preimage_range, univ_inter]
    obtain ⟨x, hx⟩ := h (H.upperVal ⁻¹' ({w | t ≤ f w} ∩ U))
      ⟨hKc.preimage H.isEmbedding_upperVal.continuous,
        e ▸ hU.preimage H.isEmbedding_upperVal.continuous⟩ ⟨q, hw⟩
    exact disjoint_left.1 hKd hx ⟨x, (H.upperVal_outCollar x).symm⟩
  obtain ⟨r, h⟩ := hl.exists_shape
  obtain ⟨s, h'⟩ := hu.exists_shape
  rw [hX] at h
  rw [hY] at h'
  rcases h with ⟨e₁, e₂, hr⟩ | ⟨e₁, e₂, hr⟩ | ⟨e₁, e₂, hr⟩ | ⟨-, -, hr⟩ <;>
    rcases h' with ⟨e₁', e₂', hs⟩ | ⟨e₁', e₂', hs⟩ | ⟨e₁', e₂', hs⟩ | ⟨-, -, hs⟩
  all_goals first
    | exact absurd hr (not_isBeside_discFrom lIn)
    | exact absurd hs (not_isBeside_discFrom uIn)
    | skip
  all_goals first | omega | skip
  · obtain rfl : s = 0 := by omega
    obtain ⟨a, b, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩, e⟩ := hs
    have : ConnectedSpace pantsMul.carrier := Manifold.PantsDomain.connectedSpace_surface
    exact absurd ((partsMeetOut_iff_of_homMk_eq (N₁ := Bord.circle) (K := pantsMul) e).2
      ⟨(1 : Circle)⟩) uOut
  obtain rfl : r = 0 := by omega
  obtain rfl : s = 1 := by omega
  obtain ⟨a, b₁, ha, hb₁, el⟩ := exists_eq_of_zero hr
  obtain ⟨a₂, b, ha₂, hb, eu⟩ := exists_eq_of_one hs
  refine ⟨a, b₁ ≫ a₂, b, ha, hb₁.comp ha₂, hb, ?_⟩
  rw [H.homMk_eq, el, eu]
  simp

include hmodel hf hc h₁ h₂ in
/-- Two circles to two without extrema, the incoming ones joined in the sublevel: they merge and
the result splits. -/
theorem exists_mul_comul (hX : componentCount X.manifold.carrier = 2)
    (hY : componentCount Y.manifold.carrier = 2)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z)
    {S : Set W.carrier} (hS : IsPreconnected S) (hSt : S ⊆ {w | f w ≤ t})
    (hmeet : ∀ x, ∃ x' ∈ connectedComponent x, W.inCollar (x', 0) ∈ S) :
    ∃ (a : X ⟶ Bord.circle ⊗ Bord.circle) (b : Bord.circle ⊗ Bord.circle ⟶ Y),
      IsDiffeoHom a ∧ IsDiffeoHom b ∧
      Bord.homMk W = a ≫ pantsMulHom ≫ pantsComulHom ≫ b := by
  have ht := mem_Ioo_of_criticalPoints hf hc h₁ h₂
  obtain ⟨H⟩ := exists_halves hf ht hc h₁ h₂
  obtain ⟨hl, hu⟩ := H.isModelHom hmodel
  have lOut := H.partsMeetOut_lower hf ht.2.le hmax
  have lIn := H.partsMeetIn_lower hf hmin
  have uOut := H.partsMeetOut_upper hf hmax
  have uIn := H.partsMeetIn_upper hf ht.1.le hmin
  obtain ⟨r, h⟩ := hl.exists_shape
  obtain ⟨s, h'⟩ := hu.exists_shape
  rw [hX] at h
  rw [hY] at h'
  rcases h with ⟨e₁, e₂, hr⟩ | ⟨e₁, e₂, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ <;>
    rcases h' with ⟨e₁', e₂', hs⟩ | ⟨e₁', e₂', hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩
  all_goals first
    | exact absurd hr (not_isBeside_discTo lOut)
    | exact absurd hr (not_isBeside_discFrom lIn)
    | exact absurd hs (not_isBeside_discTo uOut)
    | exact absurd hs (not_isBeside_discFrom uIn)
    | skip
  all_goals first | omega | skip
  swap
  · obtain rfl : r = 1 := by omega
    obtain ⟨a, b, ha, hb, el⟩ := exists_eq_of_one hr
    refine (not_isPreconnected_of_beside (W := H.lower) ⟨(1 : Circle)⟩
      (S := H.lowerVal ⁻¹' S) ?_ (fun x ↦ ?_) a b ha hb el).elim
    · rw [← H.isEmbedding_lowerVal.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset (hSt.trans H.range_lowerVal.superset)]
      exact hS
    · obtain ⟨x', hx', hxS⟩ := hmeet x
      exact ⟨x', hx',
        show H.lowerVal _ ∈ S from Set.mem_of_eq_of_mem (H.lowerVal_inCollar x') hxS⟩
  obtain rfl : r = 0 := by omega
  obtain rfl : s = 0 := by omega
  obtain ⟨a, b₁, ha, hb₁, el⟩ := exists_eq_of_zero hr
  obtain ⟨a₂, b, ha₂, hb, eu⟩ := exists_eq_of_zero hs
  refine ⟨a, b, ha, hb, ?_⟩
  rw [H.homMk_eq, el, eu]
  simp [reassoc_of% (hb₁.comp ha₂).eq_id_circle]

include hmodel hf hc h₁ h₂ in
/-- Two circles to two without extrema, the incoming ones apart in the sublevel: one splits and one
of the two merges with the other circle. -/
theorem exists_comul_mul (hX : componentCount X.manifold.carrier = 2)
    (hY : componentCount Y.manifold.carrier = 2)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z)
    {K : Set W.carrier} (hKc : IsClosed K) (hKt : K ⊆ {w | f w ≤ t})
    (hKo : ∃ U, IsOpen U ∧ K = {w | f w ≤ t} ∩ U) {x y : X.manifold.carrier}
    (hx : W.inCollar (x, 0) ∈ K) (hy : W.inCollar (y, 0) ∉ K) :
    ∃ (a : X ⟶ Bord.circle ⊗ Bord.circle) (c : Bord.circle ⊗ Bord.circle ⊗ Bord.circle ⟶
      Bord.circle ⊗ Bord.circle ⊗ Bord.circle) (b : Bord.circle ⊗ Bord.circle ⟶ Y),
      IsDiffeoHom a ∧ IsDiffeoHom c ∧ IsDiffeoHom b ∧
      Bord.homMk W =
        a ≫ (Bord.circle ◁ pantsComulHom) ≫ c ≫ (Bord.circle ◁ pantsMulHom) ≫ b := by
  have ht := mem_Ioo_of_criticalPoints hf hc h₁ h₂
  obtain ⟨H⟩ := exists_halves hf ht hc h₁ h₂
  obtain ⟨hl, hu⟩ := H.isModelHom hmodel
  have lOut := H.partsMeetOut_lower hf ht.2.le hmax
  have lIn := H.partsMeetIn_lower hf hmin
  have uOut := H.partsMeetOut_upper hf hmax
  have uIn := H.partsMeetIn_upper hf ht.1.le hmin
  obtain ⟨r, h⟩ := hl.exists_shape
  obtain ⟨s, h'⟩ := hu.exists_shape
  rw [hX] at h
  rw [hY] at h'
  rcases h with ⟨e₁, e₂, hr⟩ | ⟨e₁, e₂, hr⟩ | ⟨-, -, hr⟩ | ⟨-, -, hr⟩ <;>
    rcases h' with ⟨e₁', e₂', hs⟩ | ⟨e₁', e₂', hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩
  all_goals first
    | exact absurd hr (not_isBeside_discTo lOut)
    | exact absurd hr (not_isBeside_discFrom lIn)
    | exact absurd hs (not_isBeside_discTo uOut)
    | exact absurd hs (not_isBeside_discFrom uIn)
    | skip
  all_goals first | omega | skip
  · obtain rfl : r = 0 := by omega
    obtain ⟨a, b, ⟨φ, hφ, rfl⟩, ⟨ψ, hψ, rfl⟩, e⟩ := hr
    have : ConnectedSpace pantsMul.carrier := Manifold.PantsDomain.connectedSpace_surface
    have : IsEmpty (circlePower 0).manifold.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
    have := connectedSpace_of_homMk_eq (K := pantsMul) e
    obtain ⟨U, hU, rfl⟩ := hKo
    have e' : H.lowerVal ⁻¹' ({w | f w ≤ t} ∩ U) = H.lowerVal ⁻¹' U := by
      rw [preimage_inter, ← H.range_lowerVal, preimage_range, univ_inter]
    refine absurd ?_ hy
    rw [← H.lowerVal_inCollar]
    refine (eq_univ_iff_forall.1 (IsClopen.eq_univ
      (s := H.lowerVal ⁻¹' ({w | f w ≤ t} ∩ U)) ⟨hKc.preimage H.isEmbedding_lowerVal.continuous,
        e' ▸ hU.preimage H.isEmbedding_lowerVal.continuous⟩ ⟨H.lower.inCollar (x, 0), ?_⟩) _)
    rw [mem_preimage, H.lowerVal_inCollar]
    exact hx
  obtain rfl : r = 1 := by omega
  obtain rfl : s = 1 := by omega
  obtain ⟨a, b₁, ha, hb₁, el⟩ := exists_eq_of_one hr
  obtain ⟨a₂, b, ha₂, hb, eu⟩ := exists_eq_of_one hs
  refine ⟨a, b₁ ≫ a₂, b, ha, hb₁.comp ha₂, hb, ?_⟩
  rw [H.homMk_eq, el, eu]
  simp

end Canon.TQFT
