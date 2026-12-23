/-
Existence and disjoint unions of triangulated surfaces that extend one of their circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumCircles
import Canon.TuraevViro.ExtendedTheory.Proofs.StateSums.Extension

/-!
# Surfaces on marked curves and their disjoint unions

Every surface on a marked curve has a triangulation that extends the one of the curve.  Two such
triangulations give one of the disjoint union of their surfaces, of which they are parts.

## Main results

* `StatementNotions.StateSums.exists_extends_markedCurve`: the existence.
* `StatementNotions.StateSums.Extends.exists_sum`: the disjoint union.
-/

open Set Function CategoryTheory BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open ShortProofs.TuraevViro (exists_sum_surface)
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve)
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.StateSums

/-- **Every surface on a marked curve has a triangulation that extends the one of the curve.** -/
theorem exists_extends_markedCurve {N : BordismB.ClosedOrientedManifold 1} (A : MarkedCurve N)
    {ι : Type} {p : ι → N.carrier} (e : A.Letter ≃ ι) (hp : ∀ l, A.point l = p (e l))
    (S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N) :
    ∃ (T : SurfaceTriangulation false S p) (φ : _), Extends T A.triangulation φ := by
  obtain ⟨F⟩ := exists_triangulation_fullEnds S
    (T₀ := TriangulationB.ofIsEmpty (BordismB.ClosedOrientedManifold.empty 1).carrier)
    ⟨le_rfl, fun s hs => absurd hs (notMem_empty s)⟩ A.isOfClass
  obtain ⟨T, hT⟩ := Surfaces.exists_surfaceTriangulation F A.isOfClass (p := p) (e ∘ A.letter)
    (A.mark ∘ e.symm) (fun j => by simp [A.letter_mark])
    (fun j => by
      obtain ⟨l, rfl⟩ := e.surjective j
      rw [Function.comp_apply, e.symm_apply_apply, A.simplex_mark, hp])
    (fun u x h => congrArg e (A.letter_eq u x h)) fun u x h => A.connected u x (e.injective h)
  obtain ⟨hfree, φ, hφ, hpt⟩ := Surfaces.endMap_of_fullEnd T F hT
  obtain ⟨T', τ, h, -⟩ := exists_extends T hfree hφ.injective hpt (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.preserves_diffeomorph_refl _) surjective_id (fun _ => rfl)
    (Equiv.refl ι) (fun _ => rfl) (EndIso.refl A.triangulation fun _ => rfl)
  exact ⟨T', _, h⟩

open Classical in
/-- The vertices of the circles come first, with order `0`, and the others have order `1`. -/
def order {α β : Type*} (φ : α → β) (v : β) : ℕ :=
  if v ∈ range φ then 0 else 1

theorem order_apply {α β : Type*} (φ : α → β) (a : α) : order φ (φ a) = 0 :=
  if_pos (mem_range_self a)

theorem order_of_notMem {α β : Type*} {φ : α → β} {v : β} (h : v ∉ range φ) : order φ v = 1 :=
  if_neg h

theorem Extends.monotone_order {N : BordismB.ClosedOrientedManifold 1}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
    {T : SurfaceTriangulation false S p} {Tb : TriangulationB N.carrier}
    {φ : Fin Tb.numVertices → Fin T.triangulation.numVertices} (h : Extends T Tb φ) :
    Monotone (order φ) := fun u v huv => by
  by_cases hu : u ∈ range φ
  · obtain ⟨a, rfl⟩ := hu
    exact (order_apply φ a).trans_le (Nat.zero_le _)
  · have hv : v ∉ range φ := fun ⟨a, ha⟩ => (h.lt a u hu).not_ge (ha ▸ huv)
    rw [order_of_notMem hu, order_of_notMem hv]

variable {N₁ N₂ : BordismB.ClosedOrientedManifold 1}
  {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) (N₁.sum N₂)} {ι₁ ι₂ : Type}
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier} {T₁ : SurfaceTriangulation false S₁ p₁}
  {T₂ : SurfaceTriangulation false S₂ p₂} {Tb₁ : TriangulationB N₁.carrier}
  {Tb₂ : TriangulationB N₂.carrier}
  {φ₁ : Fin Tb₁.numVertices → Fin T₁.triangulation.numVertices}
  {φ₂ : Fin Tb₂.numVertices → Fin T₂.triangulation.numVertices}

/-- **Two surfaces that extend triangulations of their circles** make one of their disjoint
union. -/
theorem Extends.exists_sum (h₁ : Extends T₁ Tb₁ φ₁) (h₂ : Extends T₂ Tb₂ φ₂)
    (q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier)
    (hq : (S₁.orientation.sum S₂.orientation).Preserves S.orientation q)
    (hq₁ : ∀ y, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) =
      S.outCollar (⟨0, le_rfl⟩, Sum.inl y))
    (hq₂ : ∀ y, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) =
      S.outCollar (⟨0, le_rfl⟩, Sum.inr y)) :
    ∃ (T : SurfaceTriangulation false S (Sum.map p₁ p₂))
      (φ : Fin (Tb₁.sum Tb₂).numVertices → Fin T.triangulation.numVertices)
      (i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices)
      (i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices)
      (H₁ : IsPartAlong T T₁ (fun x => q (Sum.inl x)) i₁ Sum.inl)
      (H₂ : IsPartAlong T T₂ (fun x => q (Sum.inr x)) i₂ Sum.inr),
      Extends T (Tb₁.sum Tb₂) φ ∧
        Bijective (Sum.elim H₁.part.embedding.edge H₂.part.embedding.edge) ∧
        Bijective (Sum.elim H₁.part.embedding.face H₂.part.embedding.face) := by
  obtain ⟨T, i₁, i₂, H, hlt⟩ := exists_sum_surface (p := Sum.map p₁ p₂) T₁ T₂ q hq
    (j₁ := Sum.inl) (j₂ := Sum.inr) (by rw [Sum.elim_inl_inr]; exact bijective_id)
    (fun a => hq₁ _) (fun b => hq₂ _) h₁.monotone_order h₂.monotone_order
  have hν : Surjective (Sum.elim (Sum.inl : N₁.carrier → (N₁.sum N₂).carrier) Sum.inr) := by
    rintro (y | y)
    exacts [⟨Sum.inl y, rfl⟩, ⟨Sum.inr y, rfl⟩]
  have H₁ : IsPartAlong T T₁ (fun x => q (Sum.inl x)) i₁ Sum.inl :=
    ⟨H.closure.left.isDirectedPart, fun x hx => by
      have hx' := TuraevViro.CobordismTriangulation.map_mem_stdRealization i₁
        (A := T₁.triangulation.complex) (L := T.triangulation.complex)
        (fun s hs => (H.triangulation.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)) x hx
      exact ⟨hx', H.triangulation.point_left x hx hx'⟩⟩
  have H₂ : IsPartAlong T T₂ (fun x => q (Sum.inr x)) i₂ Sum.inr :=
    ⟨H.closure.right.isDirectedPart, fun x hx => by
      have hx' := TuraevViro.CobordismTriangulation.map_mem_stdRealization i₂
        (A := T₂.triangulation.complex) (L := T.triangulation.complex)
        (fun s hs => (H.triangulation.faces_iff _).2 (Or.inr ⟨s, hs, rfl⟩)) x hx
      exact ⟨hx', H.triangulation.point_right x hx hx'⟩⟩
  refine ⟨T, sumCasesV (i₁ ∘ φ₁) (i₂ ∘ φ₂), i₁, i₂, H₁, H₂,
    ⟨H.isChordFree hq₁ hq₂ hν h₁.isChordFree h₂.isChordFree, fun u v huv => ?_, fun u v hv => ?_,
      fun y => ?_⟩, H.closure.isUnion_embedding.edge, H.closure.isUnion_embedding.face⟩
  · rcases exists_inlV_or_inrV u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV v with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
        simp only [sumCasesV_inlV, sumCasesV_inrV, Function.comp_apply]
    · exact H.triangulation.strictMono_left (h₁.strictMono (strictMono_inlV.lt_iff_lt.1 huv))
    · rw [hlt, order_apply]
      exact Nat.zero_le _
    · exact absurd huv (inlV_lt_inrV b a).asymm
    · exact H.triangulation.strictMono_right (h₂.strictMono (strictMono_inrV.lt_iff_lt.1 huv))
  · rcases H.triangulation.cover v with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have hx : x ∉ range φ₁ := fun ⟨a, ha⟩ => hv ⟨inlV a, by simp [ha]⟩
      rcases exists_inlV_or_inrV u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        simp only [sumCasesV_inlV, sumCasesV_inrV, Function.comp_apply]
      · exact H.triangulation.strictMono_left (h₁.lt a x hx)
      · refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (H.triangulation.ne _ _).symm
        rw [hlt, order_apply, order_of_notMem hx] at h
        exact absurd h (by simp)
    · have hx : x ∉ range φ₂ := fun ⟨a, ha⟩ => hv ⟨inrV a, by simp [ha]⟩
      rcases exists_inlV_or_inrV u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        simp only [sumCasesV_inlV, sumCasesV_inrV, Function.comp_apply]
      · rw [hlt, order_apply]
        exact Nat.zero_le _
      · exact H.triangulation.strictMono_right (h₂.lt a x hx)
  · rcases hz : (Tb₁.sum Tb₂).toHomeomorph y with z | z
    · obtain ⟨a, rfl⟩ := Tb₁.toHomeomorph.surjective z
      let w : stdSimplex ℝ (Fin Tb₁.numVertices) :=
        ⟨a, Tb₁.complex.realization_subset_stdSimplex a.2⟩
      have hw := TuraevViro.CobordismTriangulation.map_mem_stdRealization inlV (A := Tb₁.complex)
        (L := (Tb₁.sum Tb₂).complex) (fun s hs => image_inlV_mem.2 hs) w a.2
      obtain rfl : ⟨_, hw⟩ = y := (Tb₁.sum Tb₂).toHomeomorph.injective ((sum_apply_inlV a ⟨_, hw⟩
        fun v => ShortProofs.TuraevViro.map_coordinate strictMono_inlV.injective w v).trans hz.symm)
      refine (congrArg (fun t => T.IsCirclePoint t _) ?_).mp
        (H.isCirclePoint_left hq₁ (h₁.point a))
      refine (stdSimplex.map_comp_apply _ _ w).trans (Eq.trans ?_
        (stdSimplex.map_comp_apply _ _ w).symm)
      exact congrArg (fun t => stdSimplex.map t w) (funext fun v => (sumCasesV_inlV _ _ v).symm)
    · obtain ⟨a, rfl⟩ := Tb₂.toHomeomorph.surjective z
      let w : stdSimplex ℝ (Fin Tb₂.numVertices) :=
        ⟨a, Tb₂.complex.realization_subset_stdSimplex a.2⟩
      have hw := TuraevViro.CobordismTriangulation.map_mem_stdRealization inrV (A := Tb₂.complex)
        (L := (Tb₁.sum Tb₂).complex) (fun s hs => image_inrV_mem.2 hs) w a.2
      obtain rfl : ⟨_, hw⟩ = y := (Tb₁.sum Tb₂).toHomeomorph.injective ((sum_apply_inrV a ⟨_, hw⟩
        fun v => ShortProofs.TuraevViro.map_coordinate strictMono_inrV.injective w v).trans hz.symm)
      refine (congrArg (fun t => T.IsCirclePoint t _) ?_).mp
        (H.isCirclePoint_right hq₂ (h₂.point a))
      refine (stdSimplex.map_comp_apply _ _ w).trans (Eq.trans ?_
        (stdSimplex.map_comp_apply _ _ w).symm)
      exact congrArg (fun t => stdSimplex.map t w) (funext fun v => (sumCasesV_inrV _ _ v).symm)

end StatementNotions.StateSums
