import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeWeight
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Canon.Other.Proofs.Lemmas.Skein.StatedSign.Cut

/-!
# The signed value of a stated tangle

Over a surface with one boundary edge the ends of a tangle are ordered by height. So a stated
tangle gets the value of the pairing of its ends by its arcs, times `-2` to the number of loops.
Isotopy keeps it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {R : Type*} [CommRing R]

namespace StatedTangle

open StatedSign

/-- The pairing value of the ends of a tangle times `-2` to the number of loops. -/
def signedValue (u : R) (α : StatedTangle F) : R :=
  (-2) ^ α.numLoops * pairingValue u (fun p => (α.endPoint p).height) α.state

lemma signedValue_empty (u : R) : (StatedTangle.empty F).signedValue u = 1 := by
  simp only [signedValue, StatedTangle.empty, Tangle.empty, pairingValue, pow_zero, one_mul]
  rw [Finset.prod_eq_one fun i _ => i.elim0,
    Finset.prod_eq_one fun z _ => z.ind fun i => i.elim0, one_mul]

lemma IsotopyStep.signedValue_eq
    (hF : ∀ x y : F, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y → SameBoundaryEdge x y)
    (u : R) {α β : StatedTangle F} (h : α.IsotopyStep β) :
    α.signedValue u = β.signedValue u := by
  obtain ⟨e, r, hv, hs⟩ := h
  have hl : α.numLoops = β.numLoops := by
    obtain ⟨e', -⟩ := hv
    exact Fin.equiv_iff_eq.1 ⟨e'⟩
  rw [signedValue, signedValue, hl]
  congr 1
  exact pairingValue_congr u e r (fun i b j c => hv.height_lt_iff hF (i, b) (j, c))
    fun i b => (hs i b).symm

lemma IsIsotopic.signedValue_eq
    (hF : ∀ x y : F, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y → SameBoundaryEdge x y)
    (u : R) {α β : StatedTangle F} (h : α.IsIsotopic β) :
    α.signedValue u = β.signedValue u := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel _ _ h => exact h.signedValue_eq hF u

/-- The points at the ends. -/
def endPoints (α : StatedTangle F) : Set (F × ℝ) := range fun p : α.End => (α.endPoint p).proj

lemma endPoints_eq (α : StatedTangle F) : α.endPoints = Prod.fst '' α.statedEnds := by
  rw [statedEnds, endPoints, ← range_comp]
  rfl

lemma isBoundaryPoint_of_mem_endPoints {α : StatedTangle F} {x : F × ℝ} (hx : x ∈ α.endPoints) :
    (𝓡∂ 2).IsBoundaryPoint x.1 := by
  obtain ⟨p, rfl⟩ := hx
  exact α.isTangleBand.end_boundary p.1 p.2

lemma height_mem_of_mem_endPoints {α : StatedTangle F} {x : F × ℝ} (hx : x ∈ α.endPoints) :
    x.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨p, rfl⟩ := hx
  exact α.isTangleBand.arc_height p.1 _ (by cases p.2 <;> simp [endTime])

lemma endPoints_subset_image (α : StatedTangle F) : α.endPoints ⊆ α.image :=
  range_subset_iff.2 fun p => α.component_subset_image _ (α.endPoint_mem_component p)

lemma injOn_height_endPoints
    (hF : ∀ x y : F, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y → SameBoundaryEdge x y)
    (α : StatedTangle F) : InjOn Prod.snd α.endPoints := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
  rcases eq_or_ne p q with rfl | h
  · rfl
  exact absurd e (α.isTangleBand.heights_ne p q h
    (hF _ _ (α.isTangleBand.end_boundary p.1 p.2) (α.isTangleBand.end_boundary q.1 q.2)))

variable [T2Space F]

/-- The components as pieces with the ends marked. -/
def pieces (α : StatedTangle F) : Pieces α.image where
  Loop := Fin α.numLoops
  Arc := Fin α.numArcs
  finLoop := inferInstance
  finArc := inferInstance
  piece := α.component
  endAt p := (α.endPoint p).proj
  isClosed c := (α.isCompact_component c).isClosed
  isPreconnected := α.isPreconnected_component
  nonempty := by
    rintro (l | i)
    exacts [range_nonempty _, ⟨_, α.endPoint_mem_component (i, false)⟩]
  disjoint := α.pairwise_disjoint_component
  iUnion_piece := α.iUnion_component
  endAt_mem := α.endPoint_mem_component
  endAt_injective _ _ := α.endPoint_proj_inj

lemma isParam_pieces (α : StatedTangle F) : α.pieces.IsParam := by
  refine ⟨fun i => ⟨fun t => (α.arc i t).proj, α.continuousOn_arc_proj i,
    fun s hs t ht e => (α.isTangleBand.injective i i s hs t ht e).2, rfl, rfl, rfl⟩, fun l =>
    ⟨fun t => (α.loop l t).proj, α.continuous_loop_proj l,
      fun t => congrArg Bundle.TotalSpace.proj (α.isTangleBand.loops.periodic l t),
      fun s t e => (α.isTangleBand.loops.injective l l s t e).2, rfl⟩⟩

/-- Any pieces of the image with the ends marked compute the value. -/
theorem signedValue_eq_value (α : StatedTangle F) (u : R) {X : Set (F × ℝ)} (Q : Pieces X)
    (hX : α.image = X) (hends : range Q.endAt = α.endPoints) {rk : F × ℝ → ℝ} {s : F × ℝ → ℤˣ}
    (hrk : ∀ x ∈ α.endPoints, rk x = x.2) (hs : ∀ q ∈ α.statedEnds, s q.1 = q.2) :
    α.signedValue u = Q.value u rk s := by
  subst hX
  let : Fintype α.pieces.Arc := (inferInstance : Fintype (Fin α.numArcs))
  rw [← α.pieces.value_unique Q hends.symm u rk s, Pieces.value_eq, signedValue]
  show _ = (-2 : R) ^ Nat.card (Fin α.numLoops) * _
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 2
  · exact funext fun p => (hrk _ (mem_range_self p)).symm
  · exact funext fun p => (hs ((α.endPoint p).proj, α.state p) (mem_range_self p)).symm

open scoped Classical in
/-- The signs of a set of signed points. -/
def signOf (E : Set ((F × ℝ) × ℤˣ)) (x : F × ℝ) : ℤˣ := if (x, 1) ∈ E then 1 else -1

omit [T2Space F] in
lemma signOf_eq {E : Set ((F × ℝ) × ℤˣ)} {α : StatedTangle F} (hE : E ⊆ α.statedEnds)
    {q : (F × ℝ) × ℤˣ} (hq : q ∈ E) : signOf E q.1 = q.2 := by
  obtain ⟨x, ε⟩ := q
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact if_pos hq
  · refine if_neg fun h => ?_
    obtain ⟨p, hp⟩ := hE h
    obtain ⟨p', hp'⟩ := hE hq
    obtain ⟨e, es⟩ := Prod.mk_inj.1 hp
    obtain ⟨e', es'⟩ := Prod.mk_inj.1 hp'
    obtain rfl := α.endPoint_proj_inj (e.trans e'.symm)
    exact absurd (es.symm.trans es') (by decide)

end StatedTangle

end Canon.Skein

end
