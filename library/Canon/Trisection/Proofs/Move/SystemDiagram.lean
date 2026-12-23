/-
Diagrams on the surface of a trisection from cut systems of its three faces.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Trisection.Moves
import Canon.Trisection.Proofs.DiagramPieces
import Canon.Trisection.Proofs.Loose.General
import Canon.Trisection.Proofs.Move.Colour
import Canon.Trisection.Proofs.Move.FaceDiscs
import Canon.Trisection.Proofs.Move.RayFace
import Canon.Trisection.Proofs.Move.SlideSteps

/-!
# Diagrams of three cut systems

Cut systems of the three faces of a trisection are isotopic to diagrams on its surface, unique
up to isotopy.  Neutral steps in one colour change this diagram by isotopies and handle slides,
so any two diagrams of cut systems of the same faces are joined by these.

## Main definitions and results

* `HandleCalculus.IsSameGenusMove`: a diffeomorphism, an isotopy or a handle slide of diagrams.
* `HandleCalculus.IsSystemDiagram`: a diagram isotopic to three given cut systems.
* `HandleCalculus.eqvGen_of_hasFaceDisc`.
-/

open Set Function Metric Topology Canon Relation
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- A diffeomorphism, an isotopy or a handle slide leads from one diagram to the other. -/
def IsSameGenusMove (T T' : Trisection.Diagram) : Prop :=
  Trisection.IsDiffeomorphic T T' ∨ Trisection.IsIsotopic T T' ∨ Trisection.IsHandleSlide T T'

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- On the surface of `T` the curves of each colour of `D` are isotopic to the system of that
colour. -/
def IsSystemDiagram (x : Fin 3 → CutVertex T.genus T.surface.carrier) (D : Trisection.Diagram) :
    Prop :=
  ∃ (γ : Fin 3 → Fin T.genus → Circle → T.surface.carrier)
    (hγ : Trisection.AreDiagramCurves T.genus T.k γ),
    D = .ofCurves T.surface hγ ∧ ∀ c, ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧
      h '' (⋃ i, ((x c).curve i).range) = ⋃ i, range (γ c i)

variable {x y : Fin 3 → CutVertex T.genus T.surface.carrier}

/-- An isotopy step keeps the union of the curves up to isotopy. -/
theorem exists_image_iUnion_of_isIsotopyStep {a b : CutVertex T.genus T.surface.carrier}
    (hab : a.IsIsotopyStep b) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧
      h '' (⋃ i, (a.curve i).range) = ⋃ i, (b.curve i).range := by
  obtain ⟨h, σ, hh, hi⟩ := hab
  refine ⟨h, hh, ?_⟩
  rw [image_iUnion, iUnion_congr hi]
  exact σ.iSup_comp (g := fun i => (b.curve i).range)

/-- Isotopic systems have the same diagrams. -/
theorem IsSystemDiagram.of_isIsotopyStep {D : Trisection.Diagram} (hD : IsSystemDiagram x D)
    (hxy : ∀ c, (y c).IsIsotopyStep (x c)) : IsSystemDiagram y D := by
  obtain ⟨γ, hγ, rfl, hx⟩ := hD
  refine ⟨γ, hγ, rfl, fun c => ?_⟩
  obtain ⟨h, hh, he⟩ := exists_image_iUnion_of_isIsotopyStep (hxy c)
  obtain ⟨k, hk, hke⟩ := hx c
  exact ⟨k ∘ h, (hk.isIsotopicToIdIn_univ.comp hh.isIsotopicToIdIn_univ).isCompactlyIsotopicToId,
    by rw [image_comp, he, hke]⟩

/-- Two diagrams of the same systems are isotopic. -/
theorem IsSystemDiagram.isIsotopic {D D' : Trisection.Diagram} (hD : IsSystemDiagram x D)
    (hD' : IsSystemDiagram x D') : Trisection.IsIsotopic D D' := by
  obtain ⟨γ, hγ, rfl, hx⟩ := hD
  obtain ⟨γ', hγ', rfl, hx'⟩ := hD'
  have hmove : ∀ c, ∃ Ψ : ℝ → (T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.surface.carrier),
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × T.surface.carrier => Ψ p.1 p.2) ∧
      (∀ p, Ψ 0 p = p) ∧ Ψ 1 '' (⋃ i, range (γ c i)) = ⋃ i, range (γ' c i) := fun c => by
    obtain ⟨h, hh, he⟩ := hx c
    obtain ⟨h', hh', he'⟩ := hx' c
    obtain ⟨k, hk, hkl, -⟩ := hh.isIsotopicToIdIn_univ.exists_inverse
    obtain ⟨Ψ, h1, -, h3, h4, -⟩ := hh'.isIsotopicToIdIn_univ.comp hk
    exact ⟨Ψ, h1, h3, by rw [h4, image_comp, ← he, hkl.image_image, he']⟩
  choose Ψ hΨ hΨ0 hΨ1 using hmove
  refine DiagramMoves.isIsotopic_ofCurves hγ hγ' (fun c i t u => Ψ c t (γ c i u)) (fun c i => ?_)
    (fun c i t _ => ?_) (fun c t _ i j hij => ?_) (fun c => ?_) fun c => ?_
  · exact (hΨ c).comp (contMDiff_fst.prodMk
      ((hγ.isSmoothEmbedding c i).isImmersion.contMDiff.comp contMDiff_snd))
  · exact (hγ.isSmoothEmbedding c i).diffeomorph_comp (Ψ c t)
  · simp only [range_comp']
    exact disjoint_image_of_injective (Ψ c t).injective
      (Trisection.pairwise_disjoint_of_pair (hγ.heegaard c) hij)
  · simp only [hΨ0]
  · simp only [range_comp', ← image_iUnion]
    exact hΨ1 c

/-- A slide of cut systems replaces a curve by one missing it. -/
theorem IsSlideStep.isNeutralStep {a b : CutVertex T.genus T.surface.carrier}
    (h : IsSlideStep a b) : a.IsNeutralStep b := by
  obtain ⟨i, -, σ, P, -, -, hinj, hi, -, -, hnew, hrest⟩ := h
  obtain ⟨h0, -, h3⟩ := DiagramMoves.sphere_subset_discWithHoles_two
  refine .inr ⟨i, σ, ?_, hrest⟩
  rw [← hi, ← hnew]
  refine disjoint_left.2 fun w ⟨u, hu, e⟩ ⟨v, hv, e'⟩ => ?_
  have := hinj (h0 hu) (h3 hv) (e.trans e'.symm)
  rw [this, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm.1 hv] at hu
  norm_num at hu

private theorem fin_three_cases : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

section Tube

variable (h : IsDiagramTube T X Φ piece) (hT : IsTrisection T.genus T.k piece)
include h hT

/-- Systems of the faces in general position are those of a diagram. -/
theorem exists_areDiagramCurves (z : Fin 3 → CutVertex T.genus T.surface.carrier)
    (hz : ∀ c i, HasFaceDisc piece Φ c ((z c).curve i))
    (htr : ∀ c c', c ≠ c' → ∀ i j, ((z c).curve i).IsTransverse ((z c').curve j))
    (hno : ∀ i j l, Disjoint (((z 0).curve i).range ∩ ((z 1).curve j).range)
      ((z 2).curve l).range) :
    ∃ γ : Fin 3 → Fin T.genus → Circle → T.surface.carrier,
      Trisection.AreDiagramCurves T.genus T.k γ ∧
        ∀ c i, range (γ c i) = ((z c).curve i).range := by
  have := h.compactSpace_surface
  have ht := h.isSectorTube
  choose γ hγ hγt using fun (c : Fin 3) (i : Fin T.genus) =>
    ((z c).curve i).exists_isSmoothEmbedding_circle T.surface.orientation.toOther
  have hrange : ∀ c i, range (γ c i) = ((z c).curve i).range := fun c i => by
    rw [← SimpleClosedCurve.range_ofCircle (hγ c i)]
    exact congrArg SimpleClosedCurve.range (SimpleClosedCurve.ext_toFun (funext (hγt c i)))
  exact ⟨γ, {
    isSmoothEmbedding := hγ
    transverse := fun c c' hne i l s t e =>
      linearIndependent_velocity_of_isTransverse (htr c c' hne i l) (hγt c i) (hγt c' l) e
    noTriple := fun i l m => by simpa only [hrange] using hno i l m
    heegaard := fun c => hT.exists_heegaard ht γ (fun c i => (hγ c i).isEmbedding)
      (fun c i i' hii => by simpa only [hrange] using (z c).isCutSystem.1 hii)
      (fun c => by simpa only [hrange] using (z c).isCutSystem.2)
      (fun c i => (hz c i).boundsFaceDisc hT ht (hγ c i).isEmbedding.continuous
        (hγ c i).isEmbedding.injective (hrange c i)) c }, hrange⟩

omit hT in
/-- Isotopy steps keep the discs in the faces. -/
theorem hasFaceDisc_of_isIsotopyStep {c : Fin 3} {a b : CutVertex T.genus T.surface.carrier}
    (hab : a.IsIsotopyStep b) (ha : ∀ i, HasFaceDisc piece Φ c (a.curve i)) (j : Fin T.genus) :
    HasFaceDisc piece Φ c (b.curve j) :=
  have := h.compactSpace_surface
  have := h.connectedSpace_surface
  hasFaceDisc_of_isNeutralStep T.surface.orientation.toOther h.isSectorTube (.inl hab) ha j

/-- Systems of the faces have a diagram. -/
theorem exists_isSystemDiagram (hx : ∀ c i, HasFaceDisc piece Φ c ((x c).curve i)) :
    ∃ D, IsSystemDiagram x D := by
  obtain ⟨z, hz, htr, hno⟩ := exists_generalPosition T.surface.orientation.toOther x
  obtain ⟨γ, hγ, hr⟩ := exists_areDiagramCurves h hT z
    (fun c => hasFaceDisc_of_isIsotopyStep h (hz c) (hx c)) htr hno
  refine ⟨_, γ, hγ, rfl, fun c => ?_⟩
  simp only [hr]
  exact exists_image_iUnion_of_isIsotopyStep (hz c)

/-- A slide of the system of one colour is a handle slide of diagrams. -/
theorem exists_isHandleSlide (hx : ∀ c i, HasFaceDisc piece Φ c ((x c).curve i))
    (hy : ∀ c i, HasFaceDisc piece Φ c ((y c).curve i)) {c : Fin 3}
    (hs : IsSlideStep (x c) (y c)) (hrest : ∀ d, d ≠ c → y d = x d) :
    ∃ D D', IsSystemDiagram x D ∧ IsSystemDiagram y D' ∧ Trisection.IsHandleSlide D D' := by
  classical
  set o := T.surface.orientation.toOther
  obtain ⟨i, j, σ, P, hij, hloc, hinj, hi, hj, hdis, hnew, hold⟩ := hs
  obtain ⟨hc1, hc2, hc12⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 1 ≠ c + 2 := add_one_ne c
  obtain ⟨w, hw, hw'⟩ :=
    exists_isIsotopyStep_avoiding o (x (c + 1)).curve finite_empty (x (c + 2))
  -- the curves of the colour before and after the slide are disjoint
  let A : Option (Fin T.genus) → SimpleClosedCurve (𝓡 2) T.surface.carrier :=
    fun a => a.elim ((y c).curve (σ i)) (x c).curve
  have hmiss : ∀ l, Disjoint ((y c).curve (σ i)).range ((x c).curve l).range := fun l => by
    rw [← hnew]
    obtain ⟨h0, h1, h3⟩ := DiagramMoves.sphere_subset_discWithHoles_two
    rcases eq_or_ne l i with rfl | hli
    · rw [← hi]
      refine disjoint_left.2 fun p ⟨u, hu, e⟩ ⟨v, hv, e'⟩ => ?_
      rw [hinj (h3 hu) (h0 hv) (e.trans e'.symm), mem_sphere_zero_iff_norm,
        mem_sphere_zero_iff_norm.1 hv] at hu
      norm_num at hu
    rw [hold l hli]
    exact ((y c).isCutSystem.1 (σ.injective.ne hli).symm).mono hnew.le subset_rfl
  have hA : Pairwise fun a b => Disjoint (A a).range (A b).range := by
    rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · exact hmiss b
    · exact (hmiss a).symm
    · exact (x c).isCutSystem.1 fun e => hab (congrArg some e)
  obtain ⟨φ, hφ, hgood⟩ := exists_isotopy_transverse o (Sum.elim (x (c + 1)).curve w.curve)
    (S := ⋃ a, ⋃ b, ((x (c + 1)).curve a).range ∩ (w.curve b).range)
    (finite_iUnion fun a => finite_iUnion fun b => finite_inter_range o ((hw' b).1 a)) hA
  let z : CutVertex T.genus T.surface.carrier → Fin 3 → CutVertex T.genus T.surface.carrier :=
    fun v d => if d = c then v.map φ else if d = c + 1 then x (c + 1) else w
  have hz0 : ∀ v, z v c = v.map φ := fun v => if_pos rfl
  have hz1 : ∀ v, z v (c + 1) = x (c + 1) := fun v => (if_neg hc1).trans (if_pos rfl)
  have hz2 : ∀ v, z v (c + 2) = w := fun v => (if_neg hc2).trans (if_neg hc12.symm)
  have hcases := fin_three_cases c
  -- both systems of the colour are in general position after the isotopy
  have hgen : ∀ v : CutVertex T.genus T.surface.carrier, (∀ l, ∃ a, (A a).range = (v.curve l).range)
      → (∀ d d', d ≠ d' → ∀ a b, ((z v d).curve a).IsTransverse ((z v d').curve b)) ∧
        ∀ a b l, Disjoint (((z v 0).curve a).range ∩ ((z v 1).curve b).range)
          ((z v 2).curve l).range := by
    intro v hv
    have hv1 : ∀ a (b : Fin T.genus ⊕ Fin T.genus),
        ((v.map φ).curve a).IsTransverse (Sum.elim (x (c + 1)).curve w.curve b) := fun a b => by
      obtain ⟨o', ho'⟩ := hv a
      exact ((hgood o').1 b).of_range_eq (by
        simp only [CutVertex.range_map_curve, SimpleClosedCurve.range_mapDiffeomorph, ho']) rfl
    have hv2 : ∀ (p : T.surface.carrier) a b l, p ∈ ((x (c + 1)).curve a).range →
        p ∈ (w.curve b).range → p ∈ ((v.map φ).curve l).range → False := fun p a b l ha hb hl => by
      obtain ⟨o', ho'⟩ := hv l
      refine disjoint_left.1 (hgood o').2 (?_ : p ∈ _) (mem_iUnion₂.2 ⟨a, b, ha, hb⟩)
      rwa [SimpleClosedCurve.range_mapDiffeomorph, ho', ← CutVertex.range_map_curve]
    constructor
    · intro d d' hne a b
      rcases hcases d with rfl | rfl | rfl <;> rcases hcases d' with h' | h' | h' <;>
        subst h' <;> simp only [hz0, hz1, hz2]
      · exact absurd rfl hne
      · exact hv1 a (.inl b)
      · exact hv1 a (.inr b)
      · exact (hv1 b (.inl a)).symm
      · exact absurd rfl hne
      · exact (hw' b).1 a
      · exact (hv1 b (.inr a)).symm
      · exact ((hw' a).1 b).symm
      · exact absurd rfl hne
    · intro a b l
      refine disjoint_left.2 fun p ⟨hp0, hp1⟩ hp2 => ?_
      have hall : ∀ d, ∃ m, p ∈ ((z v d).curve m).range := fun d => by
        fin_cases d
        exacts [⟨a, hp0⟩, ⟨b, hp1⟩, ⟨l, hp2⟩]
      obtain ⟨m₀, h₀⟩ := hall c
      obtain ⟨m₁, h₁⟩ := hall (c + 1)
      obtain ⟨m₂, h₂⟩ := hall (c + 2)
      rw [hz0] at h₀
      rw [hz1] at h₁
      rw [hz2] at h₂
      exact hv2 p m₁ m₂ m₀ h₁ h₂ h₀
  have hgx := hgen (x c) fun l => ⟨some l, rfl⟩
  have hgy := hgen (y c) fun l => by
    obtain ⟨l, rfl⟩ := σ.surjective l
    rcases eq_or_ne l i with rfl | hl
    · exact ⟨none, rfl⟩
    · exact ⟨some l, hold l hl⟩
  have hstep : ∀ u : Fin 3 → CutVertex T.genus T.surface.carrier, (∀ d, d ≠ c → u d = x d) →
      ∀ d, (u d).IsIsotopyStep (z (u c) d) := fun u hu d => by
    rcases hcases d with rfl | rfl | rfl
    · rw [hz0]
      exact CutVertex.isIsotopyStep_map _ hφ
    · rw [hz1, hu _ hc1]
      exact .refl _
    · rw [hz2, hu _ hc2]
      exact hw
  obtain ⟨γ, hγ, hr⟩ := exists_areDiagramCurves h hT (z (x c))
    (fun d => hasFaceDisc_of_isIsotopyStep h (hstep x (fun _ _ => rfl) d) (hx d)) hgx.1 hgx.2
  obtain ⟨γ', hγ', hr'⟩ := exists_areDiagramCurves h hT (z (y c))
    (fun d => hasFaceDisc_of_isIsotopyStep h (hstep y hrest d) (hy d)) hgy.1 hgy.2
  refine ⟨.ofCurves T.surface hγ, .ofCurves T.surface hγ',
    ⟨γ, hγ, rfl, fun d => ?_⟩, ⟨γ', hγ', rfl, fun d => ?_⟩,
    rfl, c, i, j, φ ∘ P, hij, fun d hd => ?_, fun p => ?_,
    φ.injective.injOn.comp hinj (mapsTo_univ _ _),
    ?_, ?_, fun (l : Fin T.genus) hli hlj => ?_, ?_⟩
  · simp only [hr]
    exact exists_image_iUnion_of_isIsotopyStep (hstep x (fun _ _ => rfl) d)
  · simp only [hr']
    exact exists_image_iUnion_of_isIsotopyStep (hstep y hrest d)
  · change ⋃ l, range (γ' d l) = ⋃ l, range (γ d l)
    simp only [hr, hr']
    rcases hcases d with rfl | rfl | rfl
    · exact absurd rfl hd
    · simp only [hz1]
    · simp only [hz2]
  · exact IsLocalDiffeomorphAt.comp _ _ (hloc p) (φ.isLocalDiffeomorph _)
  · change φ ∘ P '' sphere 0 (1 / 4) = range (γ c i)
    rw [image_comp, hi, hr, hz0, CutVertex.range_map_curve]
  · change φ ∘ P '' sphere 1 (1 / 4) = range (γ c j)
    rw [image_comp, hj, hr, hz0, CutVertex.range_map_curve]
  · change Disjoint (φ ∘ P '' Manifold3.discWithHoles 2) (range (γ c l))
    rw [image_comp, hr, hz0, CutVertex.range_map_curve]
    exact disjoint_image_of_injective φ.injective (hdis l hli hlj)
  · change ⋃ l, range (γ' c l) = (⋃ (l) (_ : l ≠ i), range (γ c l)) ∪ (φ ∘ P) '' sphere 0 3
    simp only [hr, hr', hz0, CutVertex.range_map_curve, image_comp, hnew, ← image_iUnion,
      ← image_union]
    refine congrArg _ (Subset.antisymm (iUnion_subset fun l => ?_)
      (union_subset (iUnion₂_subset fun l hl => ?_) (subset_iUnion_of_subset (σ i) subset_rfl)))
    · obtain ⟨l, rfl⟩ := σ.surjective l
      rcases eq_or_ne l i with rfl | hl
      · exact subset_union_right
      · exact fun p hp => .inl (mem_iUnion₂.2 ⟨l, hl, (hold l hl).ge hp⟩)
    · exact (hold l hl).le.trans (subset_iUnion_of_subset (σ l) subset_rfl)

/-- A change of one colour by a chain of neutral steps gives the same diagrams up to the moves
which keep the genus. -/
theorem eqvGen_of_isNeutralChain {c : Fin 3} {b : CutVertex T.genus T.surface.carrier}
    (hx : ∀ d i, HasFaceDisc piece Φ d ((x d).curve i)) (hch : (x c).IsNeutralChain b)
    {D : Trisection.Diagram} (hD : IsSystemDiagram x D) :
    (∀ i, HasFaceDisc piece Φ c (b.curve i)) ∧
      ∀ D', IsSystemDiagram (update x c b) D' → EqvGen IsSameGenusMove D D' := by
  have := h.compactSpace_surface
  have := h.connectedSpace_surface
  set o := T.surface.orientation.toOther
  have hup : ∀ u : CutVertex T.genus T.surface.carrier,
      (∀ i, HasFaceDisc piece Φ c (u.curve i)) →
        ∀ d i, HasFaceDisc piece Φ d ((update x c u d).curve i) := fun u hu d i => by
    rcases eq_or_ne d c with rfl | hd
    · rw [update_self]
      exact hu i
    · rw [update_of_ne hd]
      exact hx d i
  suffices hfine : ∀ u, ReflTransGen (fun a b => a.IsIsotopyStep b ∨ IsSlideStep a b) (x c) u →
      (∀ i, HasFaceDisc piece Φ c (u.curve i)) ∧
        ∀ D', IsSystemDiagram (update x c u) D' → EqvGen IsSameGenusMove D D' by
    refine hfine b ?_
    induction hch with
    | refl => exact .refl
    | tail _ hmb ih => exact ih.trans (reflTransGen_of_isNeutralStep o hmb)
  intro u hu
  induction hu with
  | refl =>
    refine ⟨hx c, fun D' hD' => .rel _ _ (.inr (.inl (hD.isIsotopic ?_)))⟩
    rwa [update_eq_self] at hD'
  | @tail m u _ hmu ih =>
    obtain ⟨hm, ih⟩ := ih
    have hu : ∀ i, HasFaceDisc piece Φ c (u.curve i) :=
      hasFaceDisc_of_isNeutralStep o h.isSectorTube (hmu.elim .inl fun hs => hs.isNeutralStep) hm
    refine ⟨hu, fun D' hD' => ?_⟩
    rcases hmu with hiso | hslide
    · refine ih D' (hD'.of_isIsotopyStep fun d => ?_)
      rcases eq_or_ne d c with rfl | hd
      · simpa only [update_self] using hiso
      · simp only [update_of_ne hd]
        exact .refl _
    · obtain ⟨E, E', hE, hE', hmove⟩ := exists_isHandleSlide h hT (x := update x c m)
        (y := update x c u) (hup m hm) (hup u hu) (c := c)
        (by simpa only [update_self] using hslide)
        fun d hd => by simp only [update_of_ne hd]
      exact (ih E hE).trans _ _ _ (.trans _ _ _ (.rel _ _ (.inr (.inr hmove)))
        (.rel _ _ (.inr (.inl (hE'.isIsotopic hD')))))

/-- Diagrams of any systems of the three faces are joined by the moves which keep the genus. -/
theorem eqvGen_of_hasFaceDisc (hx : ∀ c i, HasFaceDisc piece Φ c ((x c).curve i))
    (hy : ∀ c i, HasFaceDisc piece Φ c ((y c).curve i)) {D D' : Trisection.Diagram}
    (hD : IsSystemDiagram x D) (hD' : IsSystemDiagram y D') : EqvGen IsSameGenusMove D D' := by
  have := h.compactSpace_surface
  have hch : ∀ c, (x c).IsNeutralChain (y c) := fun c =>
    isNeutralChain_of_hasFaceDisc hT h.isSectorTube (x c) (y c) (hx c) (hy c)
  suffices key : ∀ s : Finset (Fin 3), ∀ E, IsSystemDiagram (s.piecewise y x) E →
      EqvGen IsSameGenusMove D E by
    exact key Finset.univ D' (by rwa [Finset.piecewise_univ])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro E hE
    rw [Finset.piecewise_empty] at hE
    exact .rel _ _ (.inr (.inl (hD.isIsotopic hE)))
  | insert c s hc ih =>
    intro E hE
    have hdisc : ∀ d i, HasFaceDisc piece Φ d ((s.piecewise y x d).curve i) := fun d i => by
      by_cases hd : d ∈ s
      · rw [Finset.piecewise_eq_of_mem _ _ _ hd]
        exact hy d i
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hd]
        exact hx d i
    obtain ⟨E₀, hE₀⟩ := exists_isSystemDiagram h hT hdisc
    refine (ih E₀ hE₀).trans _ _ _ ((eqvGen_of_isNeutralChain h hT hdisc (c := c) (b := y c)
      ?_ hE₀).2 E ?_)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hc]
      exact hch c
    · rwa [← Finset.piecewise_insert]

end Tube

end HandleCalculus

end
