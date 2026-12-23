/-
Tests for the moves between surgery presentations of a 3-manifold.
-/
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Published2.KirbyMoves.BlowUp.Sanity
import Canon.Published2.KirbyMoves.Presentation

/-!
# Tests for the moves between surgery presentations of a 3-manifold

* The framed links of two presentations that are related by a move are related by an isotopy, a
  blow-down or a blow-up.  The map of a blow-down exists exactly for the blow-downs of the library.
* Every blow-down and every isotopy carries a surgery presentation along.
* Example: the 3-sphere is presented by the empty link and by an unknot with framing `±1`, and the
  two presentations are related by a blow-down.
  A presentation by a trefoil is not related to one by the empty link.
* Maps that agree on the exterior up to an isotopy carry closed curves to homotopic curves.
* Every presentation is related to itself, and the moves between presentations of a closed manifold
  can be run backwards.
-/

namespace Published2.KirbyMoves.PresentationSanity

open scoped Manifold ContDiff
open Metric Set Knot.IntFramedLink.Sanity

variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-! ### The map of a blow-down -/

/-- The map of a blow-down exists exactly for the blow-downs of the library. -/
theorem exists_isBlowDownMap_iff :
    (∃ τ, IsBlowDownMap L L' τ) ↔ Kirby.IsFennRourkeBlowDown L L' := by
  constructor
  · rintro ⟨τ, k, ι, ψ, hι, hk, hψ, hU, hτ, hL'⟩
    refine ⟨k, ι, ψ, hι, hk, hψ, hU, fun i => ⟨fun t => ?_, (hL' i).2⟩⟩
    rw [(hL' i).1, hτ]
    rintro ⟨s, hs⟩
    have : ι i ∈ ({k}ᶜ : Set (Fin m)) := hι ▸ mem_range_self i
    exact this (L.toLink.injective hs).1.symm
  · rintro ⟨k, ι, ψ, hι, hk, hψ, hU, hL'⟩
    exact ⟨fun x => Kirby.fullTwistSphere (-L.framing k) (ψ x), k, ι, ψ, hι, hk, hψ, hU,
      fun x _ => rfl, fun i => ⟨fun t => Subtype.ext ((hL' i).1 t), (hL' i).2⟩⟩

/-- The great circle with framing `ε = ±1` is blown down by `-ε` full twists about it. -/
theorem isBlowDownMap_greatCircle {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsBlowDownMap (⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (⟨CGP.emptyLink, finZeroElim⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
      (Kirby.fullTwistSphere (-ε)) := by
  refine ⟨0, ⟨finZeroElim, fun i => i.elim0⟩, Diffeomorph.refl _ _ _, ?_, hε,
    Manifold.Orientation.preserves_diffeomorph_refl _, fun t => ?_, fun x _ => rfl,
    fun i => i.elim0⟩
  · ext i
    exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => absurd (Subsingleton.elim (α := Fin 1) i 0) h⟩
  · exact Knot.SphereTube.coe_greatCircle 0 t

/-! ### Agreement on the exterior -/

/-- The family of identities is an isotopy. -/
private theorem isCompactlySupportedIsotopy_refl :
    Manifold.IsCompactlySupportedIsotopy I fun _ : ℝ => Diffeomorph.refl I M ∞ :=
  ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩

/-- Maps that agree outside a tube agree on the exterior. -/
theorem agreeOutside_of_eq (T : Knot.Tube L.toLink)
    {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : ∀ x ∉ T.closedTube, g x = g' x) :
    AgreeOutside I L.toLink g g' :=
  ⟨T, fun _ => Diffeomorph.refl I M ∞, isCompactlySupportedIsotopy_refl, h⟩

/-- Maps that agree on the exterior up to an isotopy carry closed curves outside a tube to homotopic
closed curves. -/
theorem homotopic_of_agreeOutside {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : AgreeOutside I L.toLink g g') :
    ∃ T : Knot.Tube L.toLink, ∀ (γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (c c' : C(Circle, M)), (∀ z, γ z ∉ T.closedTube) → (∀ z, c z = g (γ z)) →
      (∀ z, c' z = g' (γ z)) → c.Homotopic c' := by
  obtain ⟨T, φ, ⟨hφ, hφ0, -⟩, hg⟩ := h
  refine ⟨T, fun γ c c' hγ hc hc' => ⟨⟨⟨fun p => φ (p.1 : ℝ) (c p.2), ?_⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · exact hφ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (c.continuous.comp continuous_snd))
  · change φ ((0 : unitInterval) : ℝ) (c z) = c z
    rw [Icc.coe_zero, hφ0]
    rfl
  · change φ ((1 : unitInterval) : ℝ) (c z) = c' z
    rw [Icc.coe_one, hc, hc', hg _ (hγ z)]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-! ### The framed links of related presentations -/

/-- A blow-down between presentations is a blow-down of framed links. -/
theorem isBlowDown_of_isPresentedBlowDown (h : IsPresentedBlowDown o L g L' g') :
    IsBlowDown L L' := by
  obtain ⟨-, -, τ, hτ, -⟩ := h
  exact ⟨L', exists_isBlowDownMap_iff.1 ⟨τ, hτ⟩, isotopic_refl L'⟩

/-- An isotopy between presentations is an isotopy of framed links. -/
theorem isotopicB_of_isPresentedIsotopy (h : IsPresentedIsotopy o L g L' g') : L.IsotopicB L' := by
  obtain ⟨-, -, α, e, ε, ⟨hα, hα0, -⟩, hL', -⟩ := h
  refine ⟨e, ε, ?_, fun j => (hL' j).2⟩
  set K := (L.toLink.sublink e.toEmbedding).reorient ε
  have h0 : K.mapDiffeo (α 0) = K := Knot.Link.ext fun i t => by
    rw [Knot.Link.mapDiffeo_apply, hα0]
    rfl
  have h1 : K.mapDiffeo (α 1) = L'.toLink := Knot.Link.ext fun i t => by
    rw [Knot.Link.mapDiffeo_apply]
    refine ((hL' i).1 (Knot.Link.flip (ε i) t)).symm.trans ?_
    change L'.toLink i (Knot.Link.flip (ε i) (Knot.Link.flip (ε i) t)) = _
    rw [Knot.Link.flip_flip]
  have h := Knot.Link.isotopic_of_isSmoothFamily (F := fun s => K.mapDiffeo (α s))
    (fun i => hα.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))) 0 1
  rwa [h0, h1] at h

/-- The framed links of two presentations that are related by a move are isotopic, or one of them
is a blow-down of the other. -/
theorem isotopicB_or_isBlowDown (h : IsPresentedMove o L g L' g') :
    L.IsotopicB L' ∨ IsBlowDown L L' ∨ IsBlowDown L' L :=
  h.imp isotopicB_of_isPresentedIsotopy
    (.imp isBlowDown_of_isPresentedBlowDown isBlowDown_of_isPresentedBlowDown)

/-- Every presentation is related to itself. -/
theorem isPresentedMove_refl (hg : ∃ T, Export.IsSurgeryAlong L T o g) :
    IsPresentedMove o L g L g := by
  obtain ⟨T, hT⟩ := hg
  exact Or.inl ⟨⟨T, hT⟩, ⟨T, hT⟩, fun _ => Diffeomorph.refl (𝓡 3) _ ∞, Equiv.refl _,
    fun _ => false, isCompactlySupportedIsotopy_refl, fun i => ⟨fun t => rfl, rfl⟩,
    agreeOutside_of_eq T fun x _ => rfl⟩

omit [IsManifold I ∞ M] in
/-- The end of an isotopy of a compact manifold has an inverse that is the end of an isotopy. -/
private theorem exists_isotopy_symm [CompactSpace M] {φ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (h : Manifold.IsCompactlySupportedIsotopy I φ) :
    ∃ ψ, Manifold.IsCompactlySupportedIsotopy I ψ ∧ ∀ x, ψ 1 (φ 1 x) = x := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := (Manifold.IsSmoothlyIsotopicRefl.of_family (φ := φ 1) h.1
    (fun x => by rw [h.2.1]; rfl) fun _ => rfl).symm.exists_family
  exact ⟨ψ, ⟨hψ, Diffeomorph.ext hψ0, univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩,
    fun x => by rw [hψ1, (φ 1).symm_apply_apply]⟩

/-- An isotopy between presentations of a closed manifold can be run backwards. -/
theorem isPresentedIsotopy_symm [CompactSpace M] (h : IsPresentedIsotopy o L g L' g') :
    IsPresentedIsotopy o L' g' L g := by
  obtain ⟨hg, hg', α, e, ε, hα, hL', T, φ, hφ, hT⟩ := h
  obtain ⟨β, hβ, hβα⟩ := exists_isotopy_symm hα
  obtain ⟨ψ, hψ, hψφ⟩ := exists_isotopy_symm hφ
  have hL (i : Fin n) (t : ℝ) : α 1 (L.toLink (e i) (Knot.Link.flip (ε i) t)) = L'.toLink i t := by
    refine ((hL' i).1 _).symm.trans ?_
    change L'.toLink i (Knot.Link.flip (ε i) (Knot.Link.flip (ε i) t)) = _
    rw [Knot.Link.flip_flip]
  refine ⟨hg', hg, β, e.symm, fun i => ε (e.symm i), hβ, fun i => ⟨fun t => ?_, ?_⟩, ?_⟩
  · rw [← hL, hβα, e.apply_symm_apply]
    rfl
  · rw [(hL' _).2, e.apply_symm_apply]
  · obtain ⟨K', f'⟩ := L'
    obtain rfl : ((L.toLink.sublink e.toEmbedding).reorient ε).mapDiffeo (α 1) = K' :=
      Knot.Link.ext hL
    refine ⟨(T.relabel e.toEmbedding ε).mapDiffeo (α 1), ψ, hψ, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, α 1 x = y := (α 1).surjective y
    have hx : x ∉ T.closedTube := fun hx => hy <| by
      obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨e.symm i, Knot.Tube.flipCLE (ε (e.symm i)) p, ⟨mem_univ _, ?_⟩, ?_⟩
      · cases ε (e.symm i) <;> simpa using hp
      · change α 1 (T (e (e.symm i)) (Knot.Tube.flipCLE _ (Knot.Tube.flipCLE _ p))) = _
        rw [Knot.Tube.flipCLE_flipCLE, e.apply_symm_apply]
    exact (congrArg (ψ 1) (hT x hx)).symm.trans ((hψφ _).trans (congrArg g (hβα x).symm))

/-- The moves between presentations of a closed manifold can be run backwards. -/
theorem isPresentedMove_comm [CompactSpace M] :
    IsPresentedMove o L g L' g' ↔ IsPresentedMove o L' g' L g :=
  ⟨fun h => h.imp isPresentedIsotopy_symm Or.symm, fun h => h.imp isPresentedIsotopy_symm Or.symm⟩

/-- A presentation by a trefoil, with any framing, is not related to one by the empty link. -/
theorem not_isPresentedMove_trefoil (a : ℤ)
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ¬ IsPresentedMove o (⟨Knot.torusKnot 3 2 (by decide), fun _ => a⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) g L₀ g' := by
  intro h
  rcases isotopicB_or_isBlowDown h with h | h | h
  · exact absurd (card_eq_of_isotopic h) (by decide)
  · exact Sanity.not_isBlowDown_trefoil a L₀ h
  · exact absurd (Sanity.card_eq_of_isBlowDown h) (by decide)

/-! ### Moves carry presentations along -/

section Carry

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}

/-- **Every blow-up carries a presentation along**: if `L'` is a blow-down of `L` and presents the
manifold, so does `L`, and the two presentations are related. -/
theorem exists_isPresentedBlowDown (h : Kirby.IsFennRourkeBlowDown L L')
    (hg : ∃ T', Export.IsSurgeryAlong L' T' o g) : ∃ g', IsPresentedBlowDown o L g' L' g := by
  obtain ⟨k, ι, ψ, hι, hk, hψ, hU, hL'⟩ := h
  obtain ⟨T', hT', hg'⟩ := hg
  have := hg'.1
  obtain ⟨T, hT, hgT⟩ := Export.SphereGluing.exists_isSurgeryMap_blowUp hι hk hψ hU hL' hT' hg'
  exact ⟨_, ⟨T, hT, hgT⟩, ⟨T', hT', hg'⟩, fun x => Kirby.fullTwistSphere (-L.framing k) (ψ x),
    ⟨k, ι, ψ, hι, hk, hψ, hU, fun x _ => rfl, fun i => ⟨fun t => Subtype.ext ((hL' i).1 t),
      (hL' i).2⟩⟩, agreeOutside_of_eq T fun x _ => rfl⟩

/-- **Every isotopy carries a presentation along.** -/
theorem exists_isPresentedIsotopy (h : L.IsotopicB L') (hg : ∃ T, Export.IsSurgeryAlong L T o g) :
    ∃ g', IsPresentedIsotopy o L g L' g' := by
  obtain ⟨T, hT, hgT⟩ := hg
  obtain ⟨e, ε, Φ, hΦ, hL', hf, T', hT', hg'⟩ :=
    Export.SphereGluing.exists_isSurgeryMap_of_isotopicB h hT hgT
  obtain ⟨α, hα, hα0, hα1⟩ := hΦ.exists_family
  refine ⟨g ∘ Φ.symm, ⟨T, hT, hgT⟩, ⟨T', hT', hg'⟩, α, e, ε, ⟨hα, Diffeomorph.ext hα0, univ,
    isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩, fun i => ⟨fun t => ?_, hf i⟩,
    agreeOutside_of_eq T fun x _ => ?_⟩
  · rw [hα1]
    refine (hL' i (Knot.Link.flip (ε i) t)).symm.trans ?_
    rw [Knot.Link.flip_flip]
  · rw [Function.comp_apply, Function.comp_apply, hα1, Φ.symm_apply_apply]

end Carry

/-- **The 3-sphere** is presented by the unknot with framing `ε = ±1` and by the empty link, and
the two presentations are related by a blow-down. -/
theorem isPresentedBlowDown_sphere {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ g, IsPresentedBlowDown (Manifold.sphereOrientation 3)
      (⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) g
      (⟨CGP.emptyLink, finZeroElim⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) id :=
  exists_isPresentedBlowDown (exists_isBlowDownMap_iff.1 ⟨_, isBlowDownMap_greatCircle hε⟩)
    ⟨CGP.emptyTube, fun i => i.elim0, CGP.isSurgeryMap_id_emptyTube⟩

/-- The inverse of this move, a blow-up, is a move as well. -/
theorem isPresentedMove_sphere {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ g, IsPresentedMove (Manifold.sphereOrientation 3)
      (⟨CGP.emptyLink, finZeroElim⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) id
      (⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) g :=
  (isPresentedBlowDown_sphere hε).imp fun _ h => Or.inr (Or.inr h)

end Published2.KirbyMoves.PresentationSanity
