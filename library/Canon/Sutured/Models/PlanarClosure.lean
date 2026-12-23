/-
Curves on planar auxiliary surfaces of closures.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Exists
import Canon.Lemmas.Jordan.ArcFamilyTransport

/-!
# Closures with a planar auxiliary surface

Let the auxiliary surface `T` of a closure be a sphere without open discs.  The surface of the
closure is made of `T` and of `R₊`, and also of `T` and of `R₋`.  On a side where every annulus
meets its own piece, every curve of `T` separates the surface, as it separates the sphere.  On a
connected side a circle about one edge of `T` does not separate it when there is another edge.

## Main results

* `Sutured.PlanarClosure.not_isConnected_face`: curves that separate.
* `Sutured.PlanarClosure.exists_isConnected_face`: a curve that does not.
* `Sutured.PlanarClosure.exists_closure`: closures with a planar auxiliary surface.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff
open GaugeAnalysis.Closure

noncomputable section

namespace Sutured.PlanarClosure

/-- A simple closed curve on the sphere cuts it into two open parts. -/
theorem exists_separation {c : Circle → Surface.standard 0} (hc : Continuous c)
    (hi : Injective c) {p : Surface.standard 0} (hp : p ∉ range c) :
    ∃ U V : Set (Surface.standard 0), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = (range c)ᶜ ∧
      U.Nonempty ∧ V.Nonempty := by
  let σ : Surface.standard 0 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Homeomorph.setCongr Surface.standard_zero_eq_sphere
  obtain ⟨e, he⟩ := Jordan.exists_homeomorph_onePoint_sphere (σ p)
  let ψ : ℂ → Surface.standard 0 := fun z => σ.symm (e z)
  have hψ : IsOpenEmbedding ψ :=
    σ.symm.isOpenEmbedding.comp (e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
  have hψp : ∀ z, ψ z ≠ p := fun z h => by
    have h1 : e z = e OnePoint.infty := he ▸ σ.symm_apply_eq.1 h
    exact OnePoint.coe_ne_infty z (e.injective h1)
  have hsurj : ∀ q, q ≠ p → ∃ z, ψ z = q := fun q hq => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : e.symm (σ q) = OnePoint.infty =>
      hq (σ.injective (by rw [← he, ← h, e.apply_symm_apply])))
    exact ⟨z, by show σ.symm (e z) = q; rw [hz, e.apply_symm_apply, σ.symm_apply_apply]⟩
  choose k hk using fun z => hsurj (c z) fun h => hp ⟨z, h⟩
  have hkc : Continuous k := hψ.isInducing.continuous_iff.2 (by
    rw [show ψ ∘ k = c from funext hk]
    exact hc)
  have hki : Injective k := fun z z' h => hi (by rw [← hk, ← hk, h])
  have hJ : Jordan.IsJordanCurve (range k) := ⟨k, hkc, hki, rfl⟩
  have hrange : ψ '' range k = range c := by
    rw [← range_comp]
    exact congrArg range (funext hk)
  refine ⟨ψ '' Jordan.inside (range k), (ψ '' Jordan.cell (range k))ᶜ,
    hψ.isOpenMap _ hJ.isOpen_inside,
    (hJ.isCompact_cell.image hψ.continuous).isClosed.isOpen_compl, ?_, ?_, ?_, ⟨p, ?_⟩⟩
  · exact disjoint_compl_right.mono_left (image_mono subset_union_left)
  · have hd : Disjoint (ψ '' Jordan.inside (range k)) (range c) := by
      rw [← hrange, disjoint_image_iff hψ.injective]
      exact Jordan.disjoint_inside _
    rw [Jordan.cell, image_union, hrange, compl_union]
    ext q
    by_cases hq : q ∈ ψ '' Jordan.inside (range k)
    · exact iff_of_true (Or.inl hq) (disjoint_left.1 hd hq)
    · exact ⟨fun h => h.elim (fun h => absurd h hq) And.right, fun h => Or.inr ⟨hq, h⟩⟩
  · exact (Jordan.isConnected_inside_range hkc hki).nonempty.image ψ
  · rintro ⟨z, -, hz⟩
    exact hψp z hz

/-- The discs with other radii. -/
def scaled {g n : ℕ} (d : Discs g n) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) : Discs g n :=
  let L : Fin n → ℂ ≃L[ℝ] ℂ := fun i => .smulLeft (Units.mk0 (r i) (hr i).ne')
  { disc i := d.disc i ∘ L i
    isOpenEmbedding i := (d.isOpenEmbedding i).comp (L i).toHomeomorph.isOpenEmbedding
    isLocalDiffeomorph i w := ((L i).toDiffeomorph.isLocalDiffeomorph w).comp _ _
      (d.isLocalDiffeomorph i _)
    disjoint _ _ h :=
      (d.disjoint h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _) }

theorem scaled_disc {g n : ℕ} (d : Discs g n) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (i : Fin n)
    (u : ℂ) : (scaled d r hr).disc i u = d.disc i (r i • u) := rfl

/-- The body of the discs with other radii. -/
theorem mem_body_scaled {g n : ℕ} {d : Discs g n} {r : Fin n → ℝ} {hr : ∀ i, 0 < r i}
    {q : Surface.standard g} :
    q ∈ (scaled d r hr).body ↔ ∀ i u, d.disc i u = q → r i ≤ ‖u‖ := by
  rw [Discs.mem_body]
  refine forall_congr' fun i => ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · have h1 := h ((r i)⁻¹ • u) (by
      show d.disc i (r i • ((r i)⁻¹ • u)) = q
      rw [smul_inv_smul₀ (hr i).ne', hu])
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg (hr i).le, ← div_eq_inv_mul,
      one_le_div (hr i)] at h1
  · have h1 := h (r i • u) hu
    rw [norm_smul, Real.norm_of_nonneg (hr i).le] at h1
    exact le_of_mul_le_mul_left (by linarith) (hr i)

/-- The rims are the unit circles. -/
theorem coe_rim {g n : ℕ} (d : Discs g n) (i : Fin n) (z : Circle) :
    (d.rim i z : Surface.standard g) = d.disc i z := by
  rw [Discs.coe_rim, Discs.band]
  simp [bandPolar]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {γ : SuturedManifold o} {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY}
  {τ : Icc (-1 : ℝ) 1} {P : Set M} (hF : C.IsFace τ P) {d : Discs 0 γ.numAnnuli} {φ : C.T ≃ₜ d.body}
  (hφ : ∀ i z, φ (C.edge i z) = d.rim i z)

include hF hφ

/-- **Every curve of a planar auxiliary surface separates** the surface on a side where every
annulus meets its own piece of it. -/
theorem not_isConnected_face [T2Space Y] {E : Fin γ.numAnnuli → Set M} (hE : ∀ i, IsClosed (E i))
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) (hR : P = ⋃ i, E i)
    (hcol : ∀ i z, γ.collar i (z, (τ : ℝ)) ∈ E i) (i₀ : Fin γ.numAnnuli) {c : C(Circle, C.T)}
    (hc : IsEmbedding c) (hb : Disjoint (range c) (TopManifold.boundary 2 C.T)) :
    ¬ IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ range c}) := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  let f : C.T → Surface.standard 0 := fun y => φ y
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfi : Injective f := Subtype.val_injective.comp φ.injective
  let g : C.T → Y := fun y => C.inclT (τ, y)
  have hg : Continuous g := C.inclT.continuous.comp (by fun_prop)
  -- the discs miss the curve
  let D : Fin γ.numAnnuli → Set (Surface.standard 0) := fun i => d.disc i '' closedBall 0 1
  have hrim : ∀ i z, d.disc i (z : Circle) = f (C.edge i z) := fun i z =>
    (coe_rim d i z).symm.trans (congrArg Subtype.val (hφ i z).symm)
  have hDc : ∀ i, D i ⊆ (range (f ∘ c))ᶜ := by
    rintro i _ ⟨u, hu, rfl⟩ ⟨z, hz⟩
    have h1 : 1 ≤ ‖u‖ := d.mem_body.1 (φ (c z)).2 i u hz.symm
    have h2 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hu) h1
    refine disjoint_left.1 hb (mem_range_self z) (C.boundary_eq ▸ mem_iUnion.2 ⟨i,
      ⟨u, mem_sphere_zero_iff_norm.2 h2⟩, hfi ?_⟩)
    exact (hrim i _).symm.trans hz.symm
  obtain ⟨U, V, hU, hV, hUV, hcov, hUn, hVn⟩ := exists_separation (c := f ∘ c)
    (hf.comp c.continuous) (hfi.comp hc.injective) (p := d.disc i₀ 0)
    (hDc i₀ ⟨0, by simp, rfl⟩)
  have hcov' : V ∪ U = (range (f ∘ c))ᶜ := by rw [union_comm, hcov]
  -- the closed part of the bottom for an open part of the sphere
  let part : Set (Surface.standard 0) → Set (Surface.standard 0) → Set Y := fun U V =>
    g '' {y | f y ∉ V} ∪ ⋃ i ∈ {i | D i ⊆ U}, C.inclM '' E i
  have hclosed : ∀ U V : Set (Surface.standard 0), IsOpen V → IsClosed (part U V) := fun U V hV =>
    (((hV.isClosed_compl.preimage hf).isCompact.image hg).isClosed).union
      ((toFinite _).isClosed_biUnion fun i _ =>
        ((hE i).isCompact.image C.inclM.continuous).isClosed)
  have hDUV : ∀ i, D i ⊆ U ∨ D i ⊆ V := fun i => by
    have hpre : IsPreconnected (D i) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      (d.isOpenEmbedding i).continuous.continuousOn
    exact (isPreconnected_iff_subset_of_disjoint.1 hpre) U V hU hV (hcov ▸ hDc i)
      (by rw [disjoint_iff_inter_eq_empty.1 hUV, inter_empty])
  have hmeet : ∀ U : Set (Surface.standard 0), U.Nonempty →
      (∀ i, (D i ∩ U).Nonempty → D i ⊆ U) → ∃ y, f y ∈ U := fun U ⟨q, hq⟩ hD => by
    by_cases hqb : q ∈ d.body
    · exact ⟨φ.symm ⟨q, hqb⟩, by simpa [f] using hq⟩
    · obtain ⟨i, u, hu, rfl⟩ : ∃ i u, ‖u‖ < 1 ∧ d.disc i u = q := by simpa [Discs.body] using hqb
      refine ⟨C.edge i 1, hD i ⟨_, ⟨u, mem_closedBall_zero_iff.2 hu.le, rfl⟩, hq⟩ ?_⟩
      rw [← hrim]
      exact ⟨_, by simp, rfl⟩
  have hDr : ∀ i z, f (C.edge i z) ∈ D i := fun i z =>
    hrim i z ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)
  have hER : ∀ i, E i ⊆ P := fun i => hR ▸ subset_iUnion E i
  have hEi : ∀ {i j x}, x ∈ E i → x ∈ E j → i = j := fun {i j x} hi hj =>
    by_contra fun h => disjoint_left.1 (hd h) hi hj
  let K : Set Y := C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ range c}
  have hK : ∀ y, g y ∉ K ↔ f y ∈ U ∪ V := fun y => by
    rw [hcov, not_iff_comm, mem_compl_iff, not_not]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨(τ, y), ⟨rfl, z, hfi hz⟩, rfl⟩
    · rintro ⟨⟨t, y'⟩, ⟨ht, z, rfl⟩, h⟩
      obtain rfl : t = τ := Subtype.ext ht
      exact ⟨z, congrArg f (hF.injective h)⟩
  intro hcon
  obtain ⟨w, hw, hwU, hwV⟩ := isPreconnected_closed_iff.1 hcon.isPreconnected (part U V)
    (part V U) (hclosed U V hV) (hclosed V U hU) (fun w hw => by
      rcases hF.surface_eq.subset hw.1 with ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hR ▸ hx)
        exact (hDUV i).imp (fun h => Or.inr (mem_biUnion h (mem_image_of_mem _ hi)))
          fun h => Or.inr (mem_biUnion h (mem_image_of_mem _ hi))
      · by_cases h : f y ∈ V
        exacts [Or.inr (Or.inl ⟨y, disjoint_right.1 hUV h, rfl⟩), Or.inl (Or.inl ⟨y, h, rfl⟩)])
    (by
      obtain ⟨y, hy⟩ := hmeet U hUn fun i ⟨q, hq, hqU⟩ =>
        (hDUV i).resolve_right fun h => disjoint_left.1 hUV hqU (h hq)
      exact ⟨g y, ⟨hF.surface_eq ▸ Or.inr (mem_range_self y), (hK y).2 (Or.inl hy)⟩,
        Or.inl ⟨y, disjoint_left.1 hUV hy, rfl⟩⟩)
    (by
      obtain ⟨y, hy⟩ := hmeet V hVn fun i ⟨q, hq, hqV⟩ =>
        (hDUV i).resolve_left fun h => disjoint_left.1 hUV (h hq) hqV
      exact ⟨g y, ⟨hF.surface_eq ▸ Or.inr (mem_range_self y), (hK y).2 (Or.inr hy)⟩,
        Or.inl ⟨y, disjoint_right.1 hUV hy, rfl⟩⟩)
  have hmix : ∀ {U V : Set (Surface.standard 0)}, Disjoint U V → ∀ {y i x}, f y ∈ U → D i ⊆ V →
      x ∈ E i → C.inclM x ≠ g y := fun {U V} hUV {y i x} hy hi hx h => by
    obtain ⟨j, z, rfl, rfl⟩ := hF.meet x (hER i hx) y h
    obtain rfl := hEi hx (hcol j z)
    exact disjoint_left.1 hUV hy (hi (hDr i z))
  rcases hwU with ⟨y, hy, rfl⟩ | h
  · have hyU : f y ∈ U := ((hK y).1 hw.2).resolve_right hy
    rcases hwV with ⟨y', hy', h⟩ | h
    · exact hy' (hF.injective h ▸ hyU)
    · obtain ⟨i, hi, x, hx, h⟩ := mem_iUnion₂.1 h
      exact hmix hUV hyU hi hx h
  · obtain ⟨i, hi, x, hx, rfl⟩ := mem_iUnion₂.1 h
    rcases hwV with ⟨y, hy, h⟩ | h
    · exact hmix hUV.symm (((hK y).1 (h ▸ hw.2)).resolve_left hy) hi hx h.symm
    · obtain ⟨j, hj, x', hx', h⟩ := mem_iUnion₂.1 h
      obtain rfl := hF.injOn (hER j hx') (hER i hx) h
      obtain rfl := hEi hx hx'
      have h0 : d.disc i 0 ∈ D i := ⟨0, by simp, rfl⟩
      exact disjoint_left.1 hUV (hi h0) (hj h0)

/-- **A circle about one edge does not separate** the surface on a connected side when there is
another edge. -/
theorem exists_isConnected_face (hR : IsConnected P) (hn : 2 ≤ γ.numAnnuli) :
    ∃ c : C(Circle, C.T), IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 C.T) ∧
      IsConnected (C.surface \ C.inclT '' {p | (p.1 : ℝ) = τ ∧ p.2 ∈ range c}) := by
  let i₀ : Fin γ.numAnnuli := ⟨0, by omega⟩
  let i₁ : Fin γ.numAnnuli := ⟨1, by omega⟩
  have h01 : i₁ ≠ i₀ := fun h => one_ne_zero (congrArg Fin.val h)
  have hmem : ∀ w : ℂ, 1 ≤ ‖w‖ → d.disc i₀ w ∈ d.body := fun w hw => d.mem_body.2 fun i u h => by
    obtain ⟨-, rfl⟩ := d.eq_of_disc_eq h
    exact hw
  let c₀ : Circle → d.body := fun z => ⟨d.disc i₀ (2 * z), hmem _ (by
    rw [norm_mul, Circle.norm_coe, Complex.norm_two]
    norm_num)⟩
  have hc₀ : Continuous c₀ := ((d.isOpenEmbedding i₀).continuous.comp (by fun_prop)).subtype_mk _
  let c : C(Circle, C.T) := ⟨fun z => φ.symm (c₀ z), φ.symm.continuous.comp hc₀⟩
  have hci : Injective c := fun z z' h => Circle.ext (mul_left_cancel₀ two_ne_zero
    ((d.isOpenEmbedding i₀).injective (congrArg Subtype.val (φ.symm.injective h))))
  have hcb : Disjoint (range c) (TopManifold.boundary 2 C.T) := by
    rw [C.boundary_eq, disjoint_left]
    rintro _ ⟨z, rfl⟩ h
    obtain ⟨i, w, hw⟩ := mem_iUnion.1 h
    have h1 : d.disc i (bandPolar (w, 0)) = d.disc i₀ (2 * z) :=
      congrArg Subtype.val ((hφ i w).symm.trans (φ.symm_apply_eq.1 hw.symm).symm)
    have h2 := congrArg norm (d.eq_of_disc_eq h1).2
    rw [norm_bandPolar, norm_mul, Circle.norm_coe, Complex.norm_two] at h2
    norm_num at h2
  have : T2Space C.T := C.isOfType.t2Space
  refine ⟨c, (c.continuous.isClosedEmbedding hci).isEmbedding, hcb, ?_⟩
  rw [hF.surface_diff hcb]
  let g : C.T → Y := fun y => C.inclT (τ, y)
  have hg : Continuous g := C.inclT.continuous.comp (by fun_prop)
  have hP : IsConnected (C.inclM '' P) := hR.image _ C.inclM.continuous.continuousOn
  obtain ⟨b, hbP⟩ := hP.nonempty
  refine ⟨⟨b, Or.inl hbP⟩, isPreconnected_of_forall b fun w hw => ?_⟩
  rcases hw with hw | ⟨y, hy, rfl⟩
  · exact ⟨_, subset_union_left, hbP, hw, hP.isPreconnected⟩
  -- a connected part of the body off the circle with the point and a point of an edge
  obtain ⟨W, hW, hyW, hWc, i, z, hz⟩ : ∃ W : Set d.body, IsPreconnected W ∧ φ y ∈ W ∧
      (∀ z, c₀ z ∉ W) ∧ ∃ i z, d.rim i z ∈ W := by
    have hyb : ∀ i u, d.disc i u = φ y → 1 ≤ ‖u‖ := d.mem_body.1 (φ y).2
    by_cases h : ∃ u, ‖u‖ < 2 ∧ d.disc i₀ u = φ y
    · obtain ⟨u, hu, huy⟩ := h
      have hu1 := hyb i₀ u huy
      have hu0 : 0 < ‖u‖ := by linarith
      have : PreconnectedSpace (Icc ‖u‖⁻¹ 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
      have hnorm : ∀ t : Icc ‖u‖⁻¹ 1, ‖(t : ℝ) • u‖ = t * ‖u‖ := fun t => by
        rw [norm_smul, Real.norm_of_nonneg ((inv_pos.2 hu0).le.trans t.2.1)]
      let s : Icc ‖u‖⁻¹ 1 → d.body := fun t => ⟨d.disc i₀ ((t : ℝ) • u), hmem _ (by
        rw [hnorm]
        exact (inv_le_iff_one_le_mul₀ hu0).1 t.2.1)⟩
      have hs : Continuous s :=
        ((d.isOpenEmbedding i₀).continuous.comp (by fun_prop)).subtype_mk _
      have hinv : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
      let z₀ : Circle := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne'])⟩
      refine ⟨range s, isPreconnected_range hs, ⟨⟨1, hinv, le_rfl⟩, Subtype.ext ?_⟩, ?_, i₀, z₀,
        ⟨‖u‖⁻¹, le_rfl, hinv⟩, Subtype.ext (coe_rim d i₀ z₀).symm⟩
      · show d.disc i₀ ((1 : ℝ) • u) = _
        rw [one_smul, huy]
      · rintro z ⟨t, ht⟩
        have h1 := congrArg norm ((d.isOpenEmbedding i₀).injective (congrArg Subtype.val ht))
        rw [hnorm, norm_mul, Circle.norm_coe, Complex.norm_two] at h1
        nlinarith [t.2.2]
    · obtain ⟨r, hr, hry⟩ : ∃ r : ℝ, 2 < r ∧ ∀ u, d.disc i₀ u = φ y → r ≤ ‖u‖ := by
        by_cases h' : ∃ u, d.disc i₀ u = φ y
        · obtain ⟨u, hu⟩ := h'
          refine ⟨‖u‖, lt_of_le_of_ne (not_lt.1 fun h1 => h ⟨u, h1, hu⟩) fun h2 => hy ?_,
            fun u' hu' => by rw [(d.isOpenEmbedding i₀).injective (hu'.trans hu.symm)]⟩
          refine ⟨⟨u / 2, mem_sphere_zero_iff_norm.2 (by
            rw [norm_div, ← h2, Complex.norm_two, div_self two_ne_zero])⟩,
            φ.symm_apply_eq.2 (Subtype.ext ?_)⟩
          rw [← hu]
          show d.disc i₀ (2 * (u / 2)) = _
          rw [mul_div_cancel₀ u two_ne_zero]
        · exact ⟨3, by norm_num, fun u hu => absurd ⟨u, hu⟩ h'⟩
      let r' : Fin γ.numAnnuli → ℝ := fun i => if i = i₀ then r else 1
      have hr' : ∀ i, 0 < r' i := fun i => by
        by_cases hi : i = i₀ <;> simp [r', hi]
        linarith
      have hr1 : ∀ i, 1 ≤ r' i := fun i => by
        by_cases hi : i = i₀ <;> simp [r', hi]
        linarith
      refine ⟨Subtype.val ⁻¹' (scaled d r' hr').body, ?_, ?_, fun z hz => ?_, i₁, 1, ?_⟩
      · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [Subtype.image_preimage_coe, inter_eq_right.2 fun q hq => d.mem_body.2 fun i u hu =>
          (hr1 i).trans (mem_body_scaled.1 hq i u hu)]
        exact (isConnected_iff_connectedSpace.2
          (scaled d r' hr').isOfType_body.connectedSpace).isPreconnected
      · refine mem_body_scaled.2 fun i u hu => ?_
        by_cases hi : i = i₀
        · subst hi
          simpa [r'] using hry u hu
        · simpa [r', hi] using hyb i u hu
      · have h1 := mem_body_scaled.1 hz i₀ _ rfl
        rw [norm_mul, Circle.norm_coe, Complex.norm_two] at h1
        simp [r'] at h1
        linarith
      · refine mem_body_scaled.2 fun i u hu => ?_
        obtain ⟨rfl, rfl⟩ := d.eq_of_disc_eq hu
        simp [r', h01, norm_bandPolar]
  refine ⟨C.inclM '' P ∪ g '' (φ.symm '' W), union_subset_union_right _ (image_mono ?_),
    Or.inl hbP, Or.inr ⟨y, ⟨φ y, hyW, φ.symm_apply_apply y⟩, rfl⟩,
    IsPreconnected.union' ⟨g (C.edge i z), ⟨γ.collar i (z, (τ : ℝ)),
      (hF.isSide.mem_iff i _).2 hF.isSide.sq_eq_one.ge, (C.glue i z τ).symm⟩, C.edge i z,
      ⟨d.rim i z, hz, φ.symm_apply_eq.2 (hφ i z).symm⟩, rfl⟩ hP.isPreconnected
      ((hW.image _ φ.symm.continuous.continuousOn).image _ hg.continuousOn)⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨z, hz⟩
  exact hWc z (φ.symm.injective hz ▸ hw)

omit hF hφ in
/-- A balanced sutured manifold has a closure by a sphere without discs. -/
theorem exists_closure (hγ : γ.IsBalanced) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (d : Discs 0 γ.numAnnuli)
      (φ : C.T ≃ₜ d.body), ∀ i z, φ (C.edge i z) = d.rim i z := by
  have hT := tori_eq_empty_of_meets_annuli hγ.2.2
  have : ConnectedSpace (Surface.standard 0) := (isOfType_standard 0).connectedSpace
  obtain ⟨K⟩ := exists_boundaryCollar M
  obtain ⟨d, ⟨B⟩⟩ := exists_bulk K γ 0
  obtain ⟨E⟩ := exists_endSurface γ γ.isSide_rPlus d
  obtain ⟨E'⟩ := exists_endSurface γ γ.isSide_rMinus d
  obtain ⟨h, -, ⟨S⟩⟩ := exists_seam B E E' hγ.2.2 hγ.2.1 (Classical.arbitrary _)
  have := S.compactSpace hT
  exact ⟨S.Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    S.orientation, S.closure hT, d, Homeomorph.refl d.body, fun _ _ => rfl⟩

end Sutured.PlanarClosure
