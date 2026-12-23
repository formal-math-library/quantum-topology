/-
The stages of the bands of a banded surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.LadderShape
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStages
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelReindex
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandSteps

/-!
# The stages of a banded surface

The part of a banded surface with the bands of some of its circles, closed by discs, for every
set of circles, are stages of bands, with one plan for every circle that only depends on the
shape of its band.  So the bands of all circles have one composite, in any order;
at the end the stage is the surface itself.

## Main definitions

* `TuraevViro.Surfaces.circleDisc`: the discs of a stage among those of all circles.
* `TuraevViro.Surfaces.IsBanded.stages`: **the stages.**

## Main results

* `TuraevViro.Surfaces.IsBanded.isRelabelling_univ`: the last stage is the surface.
* `TuraevViro.Surfaces.IsBanded.nonempty_stageBand`: a band between intermediate surfaces.
-/

open PreAbstractSimplicialComplex Function TuraevViro.Excision
open ShortProofs.TuraevViroExtended.Pieces

noncomputable section

namespace TuraevViro.Surfaces

variable {n N : ℕ} {J ι : Type}

/-- The discs of a stage among the outer ones and two for every circle. -/
def circleDisc (S : Set J) :
    ι ⊕ {j : J // j ∉ S} × Bool → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool :=
  Sum.map id (Prod.map (fun i => ⟨i.1, Set.notMem_empty i.1⟩) id)

/-- Different discs of a stage are different discs. -/
theorem injective_circleDisc (S : Set J) : Injective (circleDisc (ι := ι) S) :=
  Sum.map_injective.2 ⟨injective_id, Injective.prodMap
    (fun _ _ e => Subtype.ext (congrArg Subtype.val e :)) injective_id⟩

/-- Without circles these are all discs. -/
theorem bijective_circleDisc (S : Set J) (hS : ∀ j, j ∉ S) :
    Bijective (circleDisc (ι := ι) S) :=
  ⟨injective_circleDisc S, fun x => by
    rcases x with x | ⟨i, b⟩
    exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr (⟨i.1, hS i.1⟩, b), rfl⟩]⟩

namespace IsBanded

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (h : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j)

include h hmk in
/-- **A band between intermediate surfaces.** -/
theorem nonempty_stageBand {S S' : Set J} {j : J} (hj : j ∉ S) (hS' : S' = insert j S)
    {sh : LadderShape} {o : Fin (sh.period + sh.period) → Fin (N + N)}
    (hsh : IsShapeOf sh (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j)) (bandY nxt (mk j))
      (bandTurn nxt (mk j)) o)
    (U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S))
    (U' : DiscClosure (bandComplex K K₀ gA gR col S') (bandOrientation K P K₀ gA gR col S')
      (bandMarked v gA gR mk S')) :
    Nonempty (StageBand sh.plan U U' (circleDisc S) (circleDisc S')
      (Sum.inr (⟨j, Set.notMem_empty j⟩, true)) (Sum.inr (⟨j, Set.notMem_empty j⟩, false))
      (fun x => ((Fin.addCases gR gA : Fin (N + N) → Fin n) (o x.1.1),
        (Fin.addCases gR gA : Fin (N + N) → Fin n) (o x.1.2)))
      (gA (mk j), gR (mk j))) := by
  classical
  subst hS'
  obtain ⟨L, Pl, hL, hnd, hall, -, hswap⟩ := exists_bandPlan nxt (mk j)
  let jD : ι ⊕ {i : J // i ∉ insert j S} × Bool → ι ⊕ {i : J // i ∉ S} × Bool :=
    Sum.map id (Prod.map (fun i => ⟨i.1, fun hi => i.2 (Set.mem_insert_of_mem _ hi)⟩) id)
  obtain ⟨emb, tri, c, hemb, hc, -, hclose⟩ := h.exists_isBandClosure hmk hj hL hnd hall hswap U
    rfl rfl U' jD (Sum.map_injective.2 ⟨injective_id, Injective.prodMap
      (fun x y e => Subtype.ext (congrArg Subtype.val e :)) injective_id⟩)
    (fun x => by rcases x with x | ⟨i, b⟩ <;> rfl) fun x => by
      rcases x with x | ⟨⟨i, hi⟩, b⟩
      · exact ⟨fun _ => ⟨Sum.inr_ne_inl.symm, Sum.inr_ne_inl.symm⟩, fun _ => ⟨Sum.inl x, rfl⟩⟩
      refine ⟨?_, fun hne => ⟨Sum.inr (⟨i, ?_⟩, b), rfl⟩⟩
      · rintro ⟨x | ⟨⟨i', hi'⟩, b'⟩, e⟩
        · exact absurd e Sum.inl_ne_inr
        · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
          obtain rfl : i' = i := congrArg Subtype.val e₁
          constructor <;> intro e₂ <;>
            exact hi' (Set.mem_insert_iff.2 (Or.inl
              (congrArg Subtype.val (Prod.ext_iff.1 (Sum.inr_injective e₂)).1)))
      · rintro (rfl | hi')
        · cases b
          exacts [hne.2 rfl, hne.1 rfl]
        · exact hi hi'
  obtain ⟨emb', tri', hemb', hcl'⟩ := hsh.exists_isBandClosure hL hall hclose hemb
  exact ⟨⟨_, _, jD, emb', tri', c, hcl', rfl, rfl,
    funext fun x => by rcases x with x | ⟨i, b⟩ <;> rfl, hemb', hc⟩⟩

/-- **The stages of the bands** of a banded surface, by shapes of the bands of its circles. -/
def stages [DecidableEq J] (T : DiscClosure K P v) (sh : J → LadderShape)
    (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
    (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
      (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j)) :
    BandStages n (ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool) fun j => (sh j).plan where
  Disc S := ι ⊕ {j : J // j ∉ (S : Set J)} × Bool
  complex S := bandComplex K K₀ gA gR col S
  orient S := bandOrientation K P K₀ gA gR col S
  marked S := bandMarked v gA gR mk S
  closure S := (h.nonempty_discClosure T mk hmk S).some
  disc S := circleDisc (S : Set J)
  injective_disc S := injective_circleDisc (S : Set J)
  left j := Sum.inr (⟨j, Set.notMem_empty j⟩, true)
  right j := Sum.inr (⟨j, Set.notMem_empty j⟩, false)
  side j x := ((Fin.addCases gR gA : Fin (N + N) → Fin n) (o j x.1.1),
    (Fin.addCases gR gA : Fin (N + N) → Fin n) (o j x.1.2))
  cut j := (gA (mk j), gR (mk j))
  mem_faces j := (sh j).plan_spec.2.2.1
  exists_mem_word j := (sh j).exists_mem_word
  word_ne j := (sh j).word_ne
  spokes_ne j := (sh j).plan_spec.2.2.2.1
  nonempty_band {S T'} j hj hT :=
    h.nonempty_stageBand hmk (S := (S : Set J)) (S' := (T' : Set J))
      (fun hj' => hj (Finset.mem_coe.1 hj')) (by rw [hT, Finset.coe_insert]) (hsh j)
      (h.nonempty_discClosure T mk hmk _).some (h.nonempty_discClosure T mk hmk _).some

include h in
/-- **The last stage is the surface.** -/
theorem isRelabelling_univ [DecidableEq J] [Fintype J] (T : DiscClosure K P v)
    (U : DiscClosure (bandComplex K K₀ gA gR col ↑(Finset.univ : Finset J))
      (bandOrientation K P K₀ gA gR col ↑(Finset.univ : Finset J))
      (bandMarked v gA gR mk ↑(Finset.univ : Finset J))) :
    haveI : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
      ⟨fun x => x.1.2 (by simp)⟩
    IsRelabelling U T (Equiv.refl _) (Equiv.sumEmpty ι _) := by
  refine IsRelabelling.of_marked_eq U T ?_ ?_ _ fun a => ?_
  · rw [Finset.coe_univ, h.bandComplex_univ.1]
  · rw [Finset.coe_univ, h.bandComplex_univ.2]
  · rcases a with a | x
    · rfl
    · exact absurd (by simp) x.1.2

end IsBanded

end TuraevViro.Surfaces
