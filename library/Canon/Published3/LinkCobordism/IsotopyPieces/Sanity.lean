/-
Tests for the isotopy pieces of movies.
-/
import Canon.Knot.Movie.Sanity
import Canon.Lemmas.Links3.Knot.CylinderPieces
import Canon.Lemmas.Links3.Knot.KinkPieces
import Canon.Published3.LinkCobordism.IsotopyPieces
import Canon.Published3.LinkCobordism.Slice.Sanity

/-!
# Tests for isotopy pieces

* A planar isotopy between two frames of one code is a piece that relabels nothing; on the cylinder
  over a link no other relabelling is possible.
* In an isotopy of the plane no slice has a cusp.
* The first Reidemeister move is an isotopy over a round disc. An isotopy over no point of the plane
  keeps the points of the links, and every isotopy is one over the whole plane.
-/

namespace Published3.LinkCobordism.Sanity

open scoped Manifold ContDiff Topology
open Knot Diagram

noncomputable section

variable {n₀ n₁ n : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : LinkCobordism L₀ L₁} {X Y : Σ P : PD, P.Orientation} {a b : ℝ}

/-- A link cobordism that is the trace of a smooth family of links is an isotopy. -/
theorem isIsotopyPiece_of_isTrace {F : Frame X} {G : Frame Y} {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) : IsIsotopyPiece E 0 1 Φ := by
  obtain ⟨hΦ, h0, h1, hlev⟩ := h
  refine ⟨zero_le_one, fun i => (LinkCobordism.continuous_prodMk_deriv_of_family hΦ i).continuousOn,
    fun t ht => ⟨hlev t ht, fun i s => ?_⟩⟩
  rcases ht.1.eq_or_lt with rfl | h0t
  · rw [h0]
    exact (isSliceAt_zero E).2 i s
  rcases ht.2.eq_or_lt with rfl | ht1
  · have h2 : (Φ 1 i : ℝ → EuclideanSpace ℝ (Fin 3)) = G.link (e i) := funext (h1 i)
    rw [h2]
    exact (isSliceAt_one E).2 (e i) s
  · exact LinkCobordism.exists_isPositiveChart_of_levels_Icc E hΦ hlev
      (fun i => ⟨i, fun s => by rw [h0]⟩) ⟨h0t, ht1⟩ i s

/-- A planar isotopy between two frames of one code is an isotopy of the plane in which every
dart and every free loop remains itself. -/
theorem isPlanarIsotopyPiece_of_isPlanarIsotopy {F G : Frame X} {I : LinkCobordism F.link G.link}
    (h : IsPlanarIsotopy F G I) :
    IsPlanarIsotopyPiece I 0 1 F G (Equiv.refl _) (Equiv.refl _) := by
  obtain ⟨Φ, e, hT, hD, hd, hl, -⟩ := h
  refine ⟨Φ, e, isIsotopyPiece_of_isTrace hT, hT.2.1, hT.2.2.1, hD, fun x => ?_, fun j => ?_⟩
  · simp only [sub_zero, mul_one, zero_add]
    exact (hd x x).1 rfl
  · exact (hl j j).1 rfl

/-- Between any two times the cylinder over the link of a frame is an isotopy of the plane in which
every dart and every free loop remains itself. -/
theorem isPlanarIsotopyPiece_cylinder (F : Frame X) (hab : a ≤ b) :
    IsPlanarIsotopyPiece (LinkCobordism.cylinder F.link) a b F F (Equiv.refl _) (Equiv.refl _) :=
  ⟨fun _ => F.link, Equiv.refl _, isIsotopyPiece_cylinder F.link hab, rfl, fun _ _ => rfl,
    fun _ _ => ⟨F.diagram, F.isProjectionOf⟩, fun x => (carriesDart_const_iff F x x).2 rfl,
    fun _ => rfl⟩

/-- On the cylinder over the link of a frame nothing moves, so the relabelling is the identity. -/
theorem relabelling_cylinder {F : Frame X} {d : X.1.Dart ≃ X.1.Dart}
    {l : Fin X.1.loops ≃ Fin X.1.loops}
    (h : IsPlanarIsotopyPiece (LinkCobordism.cylinder F.link) a b F F d l) :
    d = Equiv.refl _ ∧ l = Equiv.refl _ := by
  obtain ⟨Φ, e, hI, ha, hb, -, hd, hl⟩ := h
  exact ⟨Equiv.ext fun x => eq_of_carriesDart_cylinder hI ha hb (hd x), Equiv.ext fun j =>
    F.loop.injective (Subtype.ext ((hl j).trans (eq_of_isIsotopyPiece_cylinder hI ha hb _)))⟩

/-- No Reidemeister move happens in an isotopy of the plane: no slice is the knot between the circle
and the circle with a kink, whose projection has a cusp. -/
theorem not_isPlanarIsotopyPiece_of_cusp {F : Frame X} {G : Frame Y} {d : X.1.Dart ≃ Y.1.Dart}
    {l : Fin X.1.loops ≃ Fin Y.1.loops} {t : ℝ} (ht : t ∈ Set.Icc a b)
    (hS : ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (kinkLink (1 / 2)).carrier) :
    ¬ IsPlanarIsotopyPiece S a b F G d l := by
  rintro ⟨Φ, e, hI, -, -, hD, -⟩
  obtain ⟨D, hD⟩ := hD t ht
  exact not_isProjectionOf_of_carrier_eq_kinkLink_half (Φ t)
    (Set.ext fun x => ((hI.2.2 t ht).1 x).symm.trans (hS x)) D hD

/-- The first Reidemeister move: the circle gets a kink, and moves over a round disc only. -/
theorem isLocalIsotopyPiece_kinkTrace :
    IsLocalIsotopyPiece kinkTrace 0 1 kinkFamily
      (Metric.closedBall Witness.kinkCentre (197 / 100)) := by
  have hκ : ∀ t x, x ∉ vertCylinder (Metric.closedBall Witness.kinkCentre (197 / 100)) →
      ((x, t) ∈ kinkTrace.carrier ↔ x ∈ (kinkLink 0).carrier) := fun t x hx =>
    mem_kinkLink_iff_of_notMem (smoothStep_nonneg _ _ t) (smoothStep_le_one _ _ t) hx
  exact ⟨isIsotopyPiece_kinkTrace zero_le_one,
    fun t _ x hx => (hκ t x hx).trans (hκ 0 x hx).symm⟩

/-- When the links move over no point of the plane, they have the same points at all times. -/
theorem carrier_eq_of_isLocalIsotopyPiece_empty
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsLocalIsotopyPiece S a b Φ ∅) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (Φ t).carrier = (Φ a).carrier :=
  Set.ext fun x => ((h.1.2.2 t ht).1 x).symm.trans ((h.2 t ht x (Set.notMem_empty _)).trans
    ((h.1.2.2 a ⟨le_rfl, h.1.1⟩).1 x))

/-- Every isotopy is one over the whole plane: whole components may move. -/
theorem isLocalIsotopyPiece_univ_iff
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsLocalIsotopyPiece S a b Φ Set.univ ↔ IsIsotopyPiece S a b Φ :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ hx => absurd (Set.mem_univ _) hx⟩⟩

end

end Published3.LinkCobordism.Sanity
