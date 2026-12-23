import Canon.Skein.Surface.Transport
import Canon.Skein.Algebra.Stacking

noncomputable section

open Set SurfaceFramedLink

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace TransportSanity

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The image has the components of `L`. -/
theorem map_ι (e : M ≃ₜ N) (L : FramedLink M) : (L.map e).ι = L.ι := rfl

/-- Each thickened annulus of the image is the annulus of `L` followed by `e`. -/
theorem map_toFun (e : M ≃ₜ N) (L : FramedLink M) (k : L.ι)
    (x : Circle × unitInterval × unitInterval) : (L.map e).toFun k x = e (L.toFun k x) := rfl

/-- The ribbon of the image is the image of the ribbon. -/
theorem map_ribbon (e : M ≃ₜ N) (L : FramedLink M) : (L.map e).ribbon = e '' L.ribbon := by
  ext y
  constructor
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩

/-- The identity homeomorphism moves nothing. -/
theorem map_refl_toFun (L : FramedLink M) (k : L.ι) (x : Circle × unitInterval × unitInterval) :
    (L.map (Homeomorph.refl M)).toFun k x = L.toFun k x := rfl

/-- Images compose. -/
theorem map_map_toFun (e : M ≃ₜ N) (e' : N ≃ₜ P) (L : FramedLink M) (k : L.ι)
    (x : Circle × unitInterval × unitInterval) :
    ((L.map e).map e').toFun k x = (L.map (e.trans e')).toFun k x := rfl

/-- Carried there and back, a link is itself. -/
theorem map_symm_map_toFun (e : M ≃ₜ N) (L : FramedLink M) (k : L.ι)
    (x : Circle × unitInterval × unitInterval) :
    ((L.map e).map e.symm).toFun k x = L.toFun k x := e.symm_apply_apply _

/-- The translated unknot has one component. -/
theorem unknot_map_card (e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) :
    Fintype.card (FramedLink.unknot.map e).ι = 1 := rfl

/-- Its thickened annulus is that of the unknot moved by `v`. -/
theorem unknot_map_addLeft_toFun (v : ℝ × ℝ × ℝ) (x : Circle × unitInterval × unitInterval) :
    (FramedLink.unknot.map (Homeomorph.addLeft v)).toFun () x = v + FramedLink.unknot.toFun () x :=
  rfl

/-- Its ribbon is the translate of the ribbon of the unknot. -/
theorem unknot_map_addLeft_ribbon (v : ℝ × ℝ × ℝ) :
    (FramedLink.unknot.map (Homeomorph.addLeft v)).ribbon =
      (fun x => v + x) '' FramedLink.unknot.ribbon :=
  map_ribbon _ _

variable {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F']

/-- `transport φ L` applies `φ` to the surface coordinate and keeps the height. -/
theorem transport_toFun (φ : F ≃ₜ F') (L : FramedLink (F × 𝕀)) (k : L.ι)
    (x : Circle × unitInterval × unitInterval) :
    (transport φ L).toFun k x = (φ (L.toFun k x).1, (L.toFun k x).2) := rfl

/-- The projected core of the image is the image of the projected core. -/
theorem core_transport (φ : F ≃ₜ F') (L : FramedLink (F × 𝕀)) (k : L.ι) (θ : Circle) :
    core (transport φ L) k θ = φ (core L k θ) := rfl

/-- Vertical framing is kept and reflected. -/
theorem isVertical_transport_iff (φ : F ≃ₜ F') (L : FramedLink (F × 𝕀)) :
    IsVertical (transport φ L) ↔ IsVertical L := by
  constructor
  · intro h k θ s
    exact φ.injective (h k θ s)
  · intro h k θ s
    exact congrArg φ (h k θ s)

/-- A curve bounds a disc exactly when its image under a homeomorphism does. -/
theorem isTrivialCurve_image_iff (φ : F ≃ₜ F') (C : Set F) :
    Surface.BoundsDisk (φ '' C) ↔ Surface.BoundsDisk C := by
  constructor
  · rintro ⟨e, he, hC⟩
    refine ⟨φ.symm ∘ e, φ.symm.isEmbedding.comp he, ?_⟩
    rw [Set.image_comp, hC, Set.image_image]
    simp
  · rintro ⟨e, he, rfl⟩
    exact ⟨φ ∘ e, φ.isEmbedding.comp he, Set.image_comp _ _ _⟩

/-- Simple diagrams of `F` correspond to simple diagrams of `F'`: the notion of the smooth surface
and the notion read on the model through `φ` agree. -/
theorem isSimpleDiagram_transport_iff (φ : F ≃ₜ F') (L : FramedLink (F × 𝕀)) :
    IsSimpleDiagram (transport φ L) ↔ IsSimpleDiagram L := by
  have hc : ∀ k, range (core (transport φ L) k) = φ '' range (core L k) := fun k => by
    rw [← Set.range_comp]; rfl
  refine and_congr (isVertical_transport_iff φ L) (and_congr ⟨fun h a b hab => ?_,
    fun h a b hab => ?_⟩ (forall_congr' fun k => by rw [hc k, isTrivialCurve_image_iff]))
  · exact h (congrArg φ hab)
  · exact h (φ.injective hab)

/-- Read through the identity of the polygon model, the polygon's own predicate is unchanged. -/
theorem isPeripheral_transport_refl {g : ℕ} {V : Finset (ClosedSurface g)}
    (L : FramedLink (FiniteTypeSurface g V × 𝕀)) :
    FiniteTypeSurface.IsPeripheral (transport (Homeomorph.refl _) L) ↔
      FiniteTypeSurface.IsPeripheral L := Iff.rfl

section Flip

/-! The source's map `S (x, t) = (x, 1 - t)` of the thickened surface turns the interval over.
On `F × 𝕀`, where the interval is the open interval between `-1` and `1`, it is
`openThickeningFlip F`, the map `(x, t) ↦ (x, -t)`, and `S(γ)` is `γ.map (openThickeningFlip F)`. -/

variable {F : Type*} [TopologicalSpace F]

/-- The image `S(γ)` of a framed link under the flip of the interval factor has the annuli of
`γ` over the same points of the surface, at the opposite heights. -/
theorem map_openThickeningFlip_toFun (L : FramedLink (F × 𝕀)) (k : L.ι)
    (x : Circle × unitInterval × unitInterval) :
    ((L.map (openThickeningFlip F)).toFun k x).1 = (L.toFun k x).1 ∧
      (((L.map (openThickeningFlip F)).toFun k x).2 : ℝ) = -((L.toFun k x).2 : ℝ) :=
  ⟨rfl, rfl⟩

/-- Flipped twice, a framed link is itself: `S(S(γ)) = γ`, as for an involution. -/
theorem map_openThickeningFlip_map_openThickeningFlip (L : FramedLink (F × 𝕀)) :
    (L.map (openThickeningFlip F)).map (openThickeningFlip F) = L := by
  obtain ⟨ι, f, hf⟩ := L
  have h : (fun k => ((openThickeningFlip F : C(F × 𝕀, F × 𝕀)).comp
      (((openThickeningFlip F : C(F × 𝕀, F × 𝕀))).comp (f k)))) = f := by
    funext k
    ext x
    · rfl
    · simp [openThickeningFlip]
  simp only [FramedLink.map]
  congr

/-- A point lies on the flipped link exactly when its mirror image lies on the link. -/
theorem mem_ribbon_map_openThickeningFlip_iff (L : FramedLink (F × 𝕀)) (p : F × 𝕀) :
    p ∈ (L.map (openThickeningFlip F)).ribbon ↔ openThickeningFlip F p ∈ L.ribbon := by
  rw [map_ribbon]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [show openThickeningFlip F (openThickeningFlip F q) = q from
      (openThickeningFlip F).left_inv q]
  · intro h
    exact ⟨_, h, (openThickeningFlip F).left_inv p⟩

/-- The flip exchanges the two halves of the thickened surface: the flipped link lies in the
lower half, at negative heights, exactly when the link lies in the upper half. -/
theorem ribbon_map_openThickeningFlip_subset_iff (L : FramedLink (F × 𝕀)) :
    (L.map (openThickeningFlip F)).ribbon ⊆ {p | (p.2 : ℝ) < 0} ↔
      L.ribbon ⊆ {p | 0 < (p.2 : ℝ)} := by
  constructor
  · intro h p hp
    have := h ((mem_ribbon_map_openThickeningFlip_iff L (openThickeningFlip F p)).2
      (by rwa [show openThickeningFlip F (openThickeningFlip F p) = p from
        (openThickeningFlip F).left_inv p]))
    have h2 : ((openThickeningFlip F p).2 : ℝ) = -(p.2 : ℝ) := rfl
    change ((openThickeningFlip F p).2 : ℝ) < 0 at this
    change 0 < (p.2 : ℝ)
    linarith
  · intro h p hp
    have := h ((mem_ribbon_map_openThickeningFlip_iff L p).1 hp)
    have h2 : ((openThickeningFlip F p).2 : ℝ) = -(p.2 : ℝ) := rfl
    change 0 < ((openThickeningFlip F p).2 : ℝ) at this
    change (p.2 : ℝ) < 0
    linarith

/-- The flip reverses the order of stacking: `S(γ)` lies below `S(δ)` exactly when `γ` lies
above `δ`.  This is the geometry behind the rule that the bar of `γ * δ` is the product of the
bars in the opposite order. -/
theorem map_openThickeningFlip_below_iff (L L' : FramedLink (F × 𝕀)) :
    (∀ p ∈ (L.map (openThickeningFlip F)).ribbon, ∀ q ∈ (L'.map (openThickeningFlip F)).ribbon,
        (p.2 : ℝ) < q.2) ↔
      ∀ p ∈ L.ribbon, ∀ q ∈ L'.ribbon, (q.2 : ℝ) < p.2 := by
  have inv : ∀ p : F × 𝕀, openThickeningFlip F (openThickeningFlip F p) = p :=
    (openThickeningFlip F).left_inv
  have neg : ∀ p : F × 𝕀, ((openThickeningFlip F p).2 : ℝ) = -(p.2 : ℝ) := fun _ => rfl
  constructor
  · intro h p hp q hq
    have := h _ ((mem_ribbon_map_openThickeningFlip_iff L _).2 (by rwa [inv]))
      _ ((mem_ribbon_map_openThickeningFlip_iff L' _).2 (by rwa [inv]))
    rw [neg, neg] at this
    linarith
  · intro h p hp q hq
    have := h _ ((mem_ribbon_map_openThickeningFlip_iff L p).1 hp)
      _ ((mem_ribbon_map_openThickeningFlip_iff L' q).1 hq)
    rw [neg, neg] at this
    linarith

/-- The flip is not the identity on framed links: a link with at least one component that lies
in the upper half of the thickened surface is moved, to the lower half. -/
theorem map_openThickeningFlip_ne_self (L : FramedLink (F × 𝕀)) [Nonempty L.ι]
    (h : L.ribbon ⊆ {p | 0 < (p.2 : ℝ)}) : L.map (openThickeningFlip F) ≠ L := by
  intro he
  obtain ⟨k⟩ := ‹Nonempty L.ι›
  have hp : L.toFun k (1, FramedLink.band 0, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ L.ribbon :=
    ⟨k, 1, 0, rfl⟩
  have h1 : 0 < ((L.toFun k (1, FramedLink.band 0, ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) :=
    h hp
  have hp' : L.toFun k (1, FramedLink.band 0, ⟨1 / 2, by norm_num, by norm_num⟩) ∈
      (L.map (openThickeningFlip F)).ribbon := by
    rw [he]
    exact hp
  have h2 : ((L.toFun k (1, FramedLink.band 0, ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) < 0 :=
    (ribbon_map_openThickeningFlip_subset_iff L).2 h hp'
  linarith

/-- The flip keeps the projection of the core to the surface. -/
theorem core_map_openThickeningFlip (L : FramedLink (F × 𝕀)) (k : L.ι) (θ : Circle) :
    core (L.map (openThickeningFlip F)) k θ = core L k θ := rfl

/-- The flip keeps vertical framing: a banded link over a diagram is flipped to one. -/
theorem isVertical_map_openThickeningFlip_iff (L : FramedLink (F × 𝕀)) :
    IsVertical (L.map (openThickeningFlip F)) ↔ IsVertical L := Iff.rfl

/-- The flip of the interval factor commutes with a homeomorphism of the surface factor. -/
theorem transport_map_openThickeningFlip {F' : Type*} [TopologicalSpace F'] (φ : F ≃ₜ F')
    (L : FramedLink (F × 𝕀)) :
    transport φ (L.map (openThickeningFlip F)) = (transport φ L).map (openThickeningFlip F') :=
  rfl

end Flip

end TransportSanity
