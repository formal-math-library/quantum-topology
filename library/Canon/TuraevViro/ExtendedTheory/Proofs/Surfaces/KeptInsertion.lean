/-
The insertions of the surfaces glued onto one kept piece.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumComplex
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandChain
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.KeptSurface

/-!
# Insertions onto a kept piece

A family of surfaces glued onto one kept piece is banded with one successor on the rims.  The
surfaces with no band are the disjoint unions of the given surfaces and the piece, closed by
discs, and all bands together are insertions from them along the letters of the middle curve
which follow the replacements.

## Main results

* `TuraevViro.Surfaces.marked_eq_of_isCirclePoint`: a vertex at a marked point is marked.
* `TuraevViro.Excision.IsInsertion.reindex`: insertions with renamed pairs.
* `TuraevViro.Surfaces.exists_keptUnion`: the surfaces with no band.
* `TuraevViro.Surfaces.exists_keptUnion_of_isEmpty`: no letters in the middle.
* `TuraevViro.Surfaces.exists_keptInsertions`: **the insertions.**
-/

universe s w v u t

open Set Function BordismB DefectTQFT AbstractSimplicialComplex PreAbstractSimplicialComplex
open CategoryTheory MonoidalCategory TensorCat TuraevViro.Excision
open ShortProofs.TuraevViroExtended
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve Piece)
open ShortProofs.TuraevViro (IsDisjointUnion exists_unionClosure)

noncomputable section

namespace TuraevViro.Excision

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}}
  {n₀ n : ℕ} {ι₀ ι Q Q' : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v}
  {A B : Q → ι₀} {j : ι → ι₀}
  {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) →
    (U.space k Y →ₗ[k] T.space k (Y ∘ j))}

/-- **An insertion with renamed pairs.** -/
theorem IsInsertion.reindex (σ : Q' ≃ Q) (h : IsInsertion.{s} k r U T A B j ins) :
    IsInsertion.{s} k r U T (A ∘ σ) (B ∘ σ) j fun Y π =>
      ins Y (σ.piCongrLeft (fun q => Y (B q) ⊗ Y (A q) ⟶ 𝟙_ (Center C)) π) where
  injective := h.injective
  projector_comp Y π := h.projector_comp Y _
  natural g π π' hg := h.natural g _ _ fun q => by
    obtain ⟨q', rfl⟩ := σ.surjective q
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
    exact hg q'
  bijOn {I} _ _ z₁ z₂ π hglue Y Y' ha hb hY := by
    classical
    let Φ : (Q → I) ≃ (Q' → I) := Equiv.arrowCongr σ.symm (Equiv.refl I)
    let _ : Fintype (Q → I) := Fintype.ofEquiv _ Φ.symm
    have ha' : ∀ l q, Y (Φ l) (A q) = z₁ (l q) := fun l q => by
      obtain ⟨q', rfl⟩ := σ.surjective q
      exact ha (Φ l) q'
    have hb' : ∀ l q, Y (Φ l) (B q) = z₂ (l q) := fun l q => by
      obtain ⟨q', rfl⟩ := σ.surjective q
      exact hb (Φ l) q'
    have key := h.bijOn z₁ z₂ π hglue (fun l => Y (Φ l)) Y' ha' hb' fun l => hY (Φ l)
    let E := Equiv.piCongrLeft (fun l' => U.space k (Y l')) Φ
    have hsum : ∀ x : ∀ l, U.space k (Y (Φ l)), (∑ l', spaceCast k T (hY l')
        (ins (Y l') (σ.piCongrLeft (fun q => Y l' (B q) ⊗ Y l' (A q) ⟶ 𝟙_ (Center C))
          fun q => castPairing (ha l' q) (hb l' q) (π (l' q))) (E x l'))) =
        ∑ l, spaceCast k T (hY (Φ l)) (ins (Y (Φ l))
          (fun q => castPairing (ha' l q) (hb' l q) (π (l q))) (x l)) := fun x => by
      refine (Fintype.sum_equiv Φ _ _ fun l => ?_).symm
      rw [Equiv.piCongrLeft_apply_apply]
      refine congrArg (fun p => spaceCast k T (hY (Φ l)) (ins (Y (Φ l)) p (x l)))
        (funext fun q => ?_)
      obtain ⟨q', rfl⟩ := σ.surjective q
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    have hmem : ∀ x : ∀ l, U.space k (Y (Φ l)),
        (∀ l', E x l' ∈ LinearMap.range (U.projector k (Y l') r)) ↔
          ∀ l, x l ∈ LinearMap.range (U.projector k (Y (Φ l)) r) := fun x => by
      refine ⟨fun hx l => ?_, fun hx l' => ?_⟩
      · have := hx (Φ l)
        rwa [Equiv.piCongrLeft_apply_apply] at this
      · obtain ⟨l, rfl⟩ := Φ.surjective l'
        rw [Equiv.piCongrLeft_apply_apply]
        exact hx l
    refine ⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun z hz => ?_⟩
    · obtain ⟨x, rfl⟩ := E.surjective y
      exact Set.mem_of_eq_of_mem (hsum x) (key.mapsTo ((hmem x).1 hy))
    · obtain ⟨x, rfl⟩ := E.surjective y
      obtain ⟨x', rfl⟩ := E.surjective y'
      exact congrArg E (key.injOn ((hmem x).1 hy) ((hmem x').1 hy')
        ((hsum x).symm.trans (he.trans (hsum x'))))
    · obtain ⟨x, hx, rfl⟩ := key.surjOn hz
      exact ⟨E x, (hmem x).2 hx, hsum x⟩

end TuraevViro.Excision

namespace TuraevViro.Surfaces

variable {N : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}

/-- **A vertex at a marked point is the marked vertex.** -/
theorem marked_eq_of_isCirclePoint (T : SurfaceTriangulation false S p) {j : ι}
    {x : Fin T.triangulation.numVertices}
    (hx : T.IsCirclePoint (stdSimplex.vertex x) (p j)) : T.marked j = x := by
  classical
  obtain ⟨hm, hme⟩ := hx
  obtain ⟨z, hz, hze⟩ := (T.simplex_marked j).symm.subset (Set.mem_singleton_iff.2 rfl)
  have hval := congrArg Subtype.val (T.triangulation.toHomeomorph.injective (hze.trans hme.symm))
  by_contra hne
  have h0 := hz.2 x (fun hmem => hne (Finset.mem_singleton.1 hmem).symm)
  rw [hval] at h0
  exact one_ne_zero (α := ℝ) ((if_pos rfl).symm.trans ((Pi.single_apply x (1 : ℝ) x).symm.trans h0))

variable {M : BordismB.ClosedOrientedManifold 1} {h : BordismB M N}
  {A₁ : MarkedCurve M} {B₁ : MarkedCurve N} {P₁ : Piece A₁ B₁ h} {R : TriangulationB h.carrier}
  {e₀ : Fin P₁.T.numVertices → Fin R.numVertices}
  {bot : Fin A₁.triangulation.numVertices → Fin R.numVertices} {Tb : TriangulationB N.carrier}
  {tb : Fin Tb.numVertices → Fin P₁.T.numVertices} {mk : B₁.Letter → Fin Tb.numVertices}

open Classical in
/-- **The union of a surface and the piece** on any complex with their triangles and discs. -/
theorem exists_keptClosure (htb : ∀ j, tb (mk j) = P₁.ι₁ (B₁.mark j))
    (RS : SurfaceTriangulation false h.bendIn (B₁.sum A₁.reverse).point)
    (hRS : RS.triangulation = P₁.T) :
    ∃ c : Fin RS.triangulation.numVertices → Fin P₁.T.numVertices,
      ∀ {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
        {T : SurfaceTriangulation false S A₁.point}
        {ιA : Fin A₁.triangulation.numVertices → Fin T.triangulation.numVertices}
        {G : SurfaceTriangulation false (glue S h) B₁.point}
        {e : Fin T.triangulation.numVertices → Fin G.triangulation.numVertices}
        {iR : Fin R.numVertices → Fin G.triangulation.numVertices},
        IsKeptGluing P₁ R e₀ bot Tb tb mk T ιA G e iR →
        ∀ {ι' : Type} {K : PreAbstractSimplicialComplex (Fin G.triangulation.numVertices)}
          {P : Set (Fin 3 → Fin G.triangulation.numVertices)}
          {v : ι' → Fin G.triangulation.numVertices},
          (∀ s, s ∈ K.faces ↔ (∃ a ∈ T.triangulation.faces, a.image e = s) ∨
            ∃ b ∈ P₁.T.faces, b.image (iR ∘ e₀) = s) →
          (∀ a b d, {a, b, d} ∈ K.faces →
            (![a, b, d] ∈ P ↔
              G.triangulation.IsPositiveOrdering (glue S h).orientation ![a, b, d])) →
          ∀ (j₁ : A₁.Letter → ι') (j₂ : B₁.Letter ⊕ A₁.Letter → ι'), Bijective (Sum.elim j₁ j₂) →
            (∀ q, v (j₁ q) = e (ιA (A₁.mark q))) → (∀ x, v (j₂ (Sum.inl x)) = G.marked x) →
            (∀ q, v (j₂ (Sum.inr q)) = iR (e₀ (P₁.ι₀ (A₁.mark q)))) →
            ∃ W : DiscClosure K P v,
              IsDisjointUnion W T.closure RS.closure e ((iR ∘ e₀) ∘ c) j₁ j₂ := by
  obtain ⟨K, sm, mk', sim, D⟩ := RS
  dsimp only at hRS
  subst hRS
  -- the marked vertices of the piece
  have hRmark : ∀ x : (B₁.sum A₁.reverse).Letter, mk' x =
      Sum.elim (fun j => P₁.ι₁ (B₁.mark j)) (fun j => P₁.ι₀ (A₁.mark j)) x := by
    intro x
    let RS : SurfaceTriangulation false h.bendIn (B₁.sum A₁.reverse).point :=
      ⟨P₁.T, sm, mk', sim, D⟩
    have hbend : Sum.elim (fun j => P₁.ι₁ (B₁.mark j)) (fun j => P₁.ι₀ (A₁.mark j)) x =
        P₁.bend.ι₁ ((B₁.sum A₁.reverse).mark x) := by
      rcases x with x | x
      exacts [(sumCasesV_inlV _ _ _).symm, (sumCasesV_inrV _ _ _).symm]
    rw [hbend]
    refine marked_eq_of_isCirclePoint RS (j := x) ?_
    let T₂ := (B₁.sum A₁.reverse).triangulation
    let y := T₂.complex.vertex ((B₁.sum A₁.reverse).mark x)
    have hy : T₂.toHomeomorph y = (B₁.sum A₁.reverse).point x :=
      eq_of_mem_singleton ((B₁.sum A₁.reverse).simplex_mark x ▸ ⟨y, by
        rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self _),
        rfl⟩)
    have hmem : (stdSimplex.vertex (P₁.bend.ι₁ ((B₁.sum A₁.reverse).mark x)) :
        Fin P₁.T.numVertices → ℝ) ∈ P₁.T.complex.stdRealization := by
      have h' := (P₁.T.complex.vertex (P₁.bend.ι₁ ((B₁.sum A₁.reverse).mark x))).2
      exact (congrArg (· ∈ P₁.T.complex.stdRealization) (coe_vertex ..)).mp h'
    refine ⟨hmem, (P₁.bend.apply₁ y ⟨_, hmem⟩ fun w => ?_).trans ?_⟩
    · show (Pi.single _ (1 : ℝ) : Fin P₁.T.numVertices → ℝ) (P₁.bend.ι₁ w) = _
      refine Eq.trans ?_ (vertex_apply ..).symm
      refine (Pi.single_apply ..).trans (ite_congr (propext ⟨fun he => ?_, fun he => ?_⟩)
        (fun _ => rfl) fun _ => rfl)
      exacts [(P₁.bend.strictMono₁.injective he), he ▸ rfl]
    · show h.bendIn.outCollar _ = h.bendIn.outCollar _
      rw [halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl, hy]
  refine ⟨id, fun {S T ιA G e iR} hG {ι' K P v} hK hP j₁ j₂ hj hv₁ hv₂ hv₃ => ?_⟩
  refine exists_unionClosure T.closure D hG.exact_gluing.strictMono_part hG.strictMono_piece
    (fun x y => (hG.lt y x).ne') hG.cover hK (fun t => ?_) (fun t => ?_) hj (fun q => ?_)
    (fun x => ?_)
  · exact (hP _ _ _ ((hK _).2 (Or.inl ⟨_, t.2.2.2, by simp⟩))).trans
      (orientation_iff_of_map hG.coherent hG.coherent_part hG.positive_part t.2.2.2)
  · exact (hP _ _ _ ((hK _).2 (Or.inr ⟨_, t.2.2.2, by simp⟩))).trans
      (orientation_iff_of_map hG.coherent P₁.isCoherent hG.positive_piece t.2.2.2)
  · refine (hv₁ q).trans (congrArg e (marked_eq_of_isCirclePoint T ?_).symm)
    have hy : A₁.triangulation.toHomeomorph (A₁.triangulation.complex.vertex (A₁.mark q)) =
        A₁.point q :=
      eq_of_mem_singleton (A₁.simplex_mark q ▸ ⟨_, by
        rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self _),
        rfl⟩)
    have hc := hG.circlePoint_part (A₁.triangulation.complex.vertex (A₁.mark q))
    rw [hy] at hc
    have hv : (⟨_, A₁.triangulation.complex.realization_subset_stdSimplex
        (A₁.triangulation.complex.vertex (A₁.mark q)).2⟩ :
          stdSimplex ℝ (Fin A₁.triangulation.numVertices)) = stdSimplex.vertex (A₁.mark q) :=
      Subtype.ext (coe_vertex (K := A₁.triangulation.complex) (A₁.mark q))
    rw [hv, stdSimplex.map_vertex] at hc
    exact hc
  · rcases x with x | x
    · exact (hv₂ x).trans ((hG.marked_eq x).trans
        (congrArg (iR ∘ e₀) ((htb x).trans (hRmark (Sum.inl x)).symm)))
    · exact (hv₃ x).trans (congrArg (iR ∘ e₀) (hRmark (Sum.inr x)).symm)

open Classical in
/-- **The surface with no band**: the disjoint union of the given surface and of the piece, the
letters of the middle curve on the two rims. -/
theorem exists_keptUnion (htb : ∀ j, tb (mk j) = P₁.ι₁ (B₁.mark j))
    (RS : SurfaceTriangulation false h.bendIn (B₁.sum A₁.reverse).point)
    (hRS : RS.triangulation = P₁.T) :
    ∃ c : Fin RS.triangulation.numVertices → Fin P₁.T.numVertices,
      ∀ {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
        {T : SurfaceTriangulation false S A₁.point}
        {ιA : Fin A₁.triangulation.numVertices → Fin T.triangulation.numVertices}
        {G : SurfaceTriangulation false (glue S h) B₁.point}
        {e : Fin T.triangulation.numVertices → Fin G.triangulation.numVertices}
        {iR : Fin R.numVertices → Fin G.triangulation.numVertices},
        IsKeptGluing P₁ R e₀ bot Tb tb mk T ιA G e iR →
        ∃ W : DiscClosure
            (bandComplex G.triangulation.complex.toPreAbstractSimplicialComplex
              (imageUnion T.triangulation.complex.toPreAbstractSimplicialComplex
                P₁.T.complex.toPreAbstractSimplicialComplex e (iR ∘ e₀))
              (e ∘ ιA) ((iR ∘ e₀) ∘ P₁.ι₀) A₁.letter ∅)
            (bandOrientation G.triangulation.complex.toPreAbstractSimplicialComplex
              {s | G.triangulation.IsPositiveOrdering (glue S h).orientation s}
              (imageUnion T.triangulation.complex.toPreAbstractSimplicialComplex
                P₁.T.complex.toPreAbstractSimplicialComplex e (iR ∘ e₀))
              (e ∘ ιA) ((iR ∘ e₀) ∘ P₁.ι₀) A₁.letter ∅)
            (bandMarked G.marked (e ∘ ιA) ((iR ∘ e₀) ∘ P₁.ι₀) A₁.mark ∅),
          IsDisjointUnion W T.closure RS.closure e ((iR ∘ e₀) ∘ c)
            (fun q => rimDisc q true)
            (Sum.elim (fun x => Sum.inl x) fun q => rimDisc q false) := by
  obtain ⟨c, hc⟩ := exists_keptClosure (e₀ := e₀) (bot := bot) htb RS hRS
  refine ⟨c, fun {S T ιA G e iR} hG => hc hG (fun s => ?_) (fun a b d hf => ?_) _ _ ⟨?_, ?_⟩
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩
  · refine ⟨fun hs => hs.2.resolve_right fun ⟨_, hj, _⟩ => hj, fun hs => ⟨?_, Or.inl hs⟩⟩
    rcases hs with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    exacts [hG.exact_gluing.image_part_mem a ha, hG.image_piece_mem b hb]
  · exact mem_bandOrientation.trans (and_iff_left hf)
  · refine Injective.sumElim (fun a b hab => ?_) (Injective.sumElim Sum.inl_injective
      (fun a b hab => ?_) fun a b => Sum.inl_ne_inr) fun a b => ?_
    · exact congrArg (fun z => z.1.1) (Sum.inr_injective hab)
    · exact congrArg (fun z => z.1.1) (Sum.inr_injective hab)
    · rcases b with b | b
      · exact Sum.inr_ne_inl
      · exact fun hab => Bool.noConfusion (congrArg Prod.snd (Sum.inr_injective hab))
  · rintro (x | ⟨⟨q, hq⟩, b⟩)
    · exact ⟨Sum.inr (Sum.inl x), rfl⟩
    · cases b
      exacts [⟨Sum.inr (Sum.inr q), rfl⟩, ⟨Sum.inl q, rfl⟩]

open Classical in
/-- **Without letters in the middle** the glued surface is itself the disjoint union. -/
theorem exists_keptUnion_of_isEmpty [IsEmpty A₁.Letter]
    (htb : ∀ j, tb (mk j) = P₁.ι₁ (B₁.mark j))
    (RS : SurfaceTriangulation false h.bendIn (B₁.sum A₁.reverse).point)
    (hRS : RS.triangulation = P₁.T) :
    ∃ c : Fin RS.triangulation.numVertices → Fin P₁.T.numVertices,
      ∀ {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
        {T : SurfaceTriangulation false S A₁.point}
        {ιA : Fin A₁.triangulation.numVertices → Fin T.triangulation.numVertices}
        {G : SurfaceTriangulation false (glue S h) B₁.point}
        {e : Fin T.triangulation.numVertices → Fin G.triangulation.numVertices}
        {iR : Fin R.numVertices → Fin G.triangulation.numVertices},
        IsKeptGluing P₁ R e₀ bot Tb tb mk T ιA G e iR →
        IsDisjointUnion G.closure T.closure RS.closure e ((iR ∘ e₀) ∘ c)
          isEmptyElim (Sum.elim id fun q : A₁.Letter => isEmptyElim q) := by
  obtain ⟨c, hc⟩ := exists_keptClosure (e₀ := e₀) (bot := bot) htb RS hRS
  refine ⟨c, fun {S T ιA G e iR} hG => ?_⟩
  have hfaces : ∀ s, s ∈ G.triangulation.complex.toPreAbstractSimplicialComplex.faces ↔
      (∃ a ∈ T.triangulation.faces, a.image e = s) ∨
        ∃ b ∈ P₁.T.faces, b.image (iR ∘ e₀) = s := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rcases hG.cases s hs with h₁ | h₁ | ⟨t, ht, -⟩
      · exact Or.inl h₁
      · exact Or.inr h₁
      · obtain ⟨v, -⟩ := A₁.triangulation.nonempty_of_mem _ ht.1
        exact isEmptyElim (A₁.letter v)
    · rcases hs with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      exacts [hG.exact_gluing.image_part_mem a ha, hG.image_piece_mem b hb]
  have hbij : Bijective (Sum.elim (fun q : A₁.Letter => (isEmptyElim q : B₁.Letter))
      (Sum.elim id fun q : A₁.Letter => isEmptyElim q)) :=
    ⟨by
      rintro (a | (a | a)) (b | (b | b)) hab
      all_goals first
        | exact isEmptyElim a
        | exact isEmptyElim b
        | exact congrArg (Sum.inr ∘ Sum.inl) hab,
      fun x => ⟨Sum.inr (Sum.inl x), rfl⟩⟩
  obtain ⟨W, hW⟩ := hc hG (K := G.triangulation.complex.toPreAbstractSimplicialComplex)
    (P := {s | G.triangulation.IsPositiveOrdering (glue S h).orientation s}) (v := G.marked)
    hfaces (fun _ _ _ _ => Iff.rfl) _ _ hbij isEmptyElim (fun _ => rfl) isEmptyElim
  exact (ShortProofs.TuraevViro.subsingleton_discClosure.elim W G.closure) ▸ hW

variable {σ : Type t} {S' : σ → BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {T : ∀ o, SurfaceTriangulation false (S' o) A₁.point}
  {ιA : ∀ o, Fin A₁.triangulation.numVertices → Fin (T o).triangulation.numVertices}
  {G : ∀ o, SurfaceTriangulation false (glue (S' o) h) B₁.point}
  {e : ∀ o, Fin (T o).triangulation.numVertices → Fin (G o).triangulation.numVertices}
  {iR : ∀ o, Fin R.numVertices → Fin (G o).triangulation.numVertices}

/-- Surfaces glued onto one piece are banded with one successor. -/
theorem exists_isBanded_kept
    (hG : ∀ o, IsKeptGluing P₁ R e₀ bot Tb tb mk (T o) (ιA o) (G o) (e o) (iR o)) :
    ∃ nxt : Equiv.Perm (Fin A₁.triangulation.numVertices), ∀ o,
      IsBanded (G o).triangulation.complex.toPreAbstractSimplicialComplex
        {s | (G o).triangulation.IsPositiveOrdering (glue (S' o) h).orientation s}
        (imageUnion (T o).triangulation.complex.toPreAbstractSimplicialComplex
          P₁.T.complex.toPreAbstractSimplicialComplex (e o) (iR o ∘ e₀))
        (partOrientation {s | (G o).triangulation.IsPositiveOrdering (glue (S' o) h).orientation s}
          (imageUnion (T o).triangulation.complex.toPreAbstractSimplicialComplex
            P₁.T.complex.toPreAbstractSimplicialComplex (e o) (iR o ∘ e₀)))
        (e o ∘ ιA o) ((iR o ∘ e₀) ∘ P₁.ι₀) A₁.letter nxt := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨o₀⟩⟩
  · exact ⟨1, isEmptyElim⟩
  -- the successor of a banded surface is that of the rim of the piece
  choose nxt hnxt using fun o => (hG o).exists_isBanded
  refine ⟨nxt o₀, fun o => ?_⟩
  have heq : nxt o = nxt o₀ := by
    refine Equiv.ext fun u => ?_
    have hstep : ∀ o, ∃ d : P₁.T.complex.toPreAbstractSimplicialComplex.Dart,
        IsFree (positive P₁.bend) d ∧ d.1 = (P₁.ι₀ u, P₁.ι₀ (nxt o u)) := fun o => by
      obtain ⟨d, hd, hd₁⟩ := (hnxt o).free_next u
      have hne : P₁.ι₀ u ≠ P₁.ι₀ (nxt o u) := fun he =>
        (hnxt o).nxt_ne u (P₁.strictMono₀.injective he).symm
      have hf : ({P₁.ι₀ u, P₁.ι₀ (nxt o u)} : Finset _) ∈ P₁.T.faces := by
        have hd₂ := d.2.2
        rw [hd₁] at hd₂
        rcases hd₂ with ⟨a, -, hae⟩ | ⟨b, hb, hbe⟩
        · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hae.ge (Finset.mem_insert_self _ _))
          exact absurd hx.symm ((hG o).lt (P₁.ι₀ u) x).ne
        · have : b = {P₁.ι₀ u, P₁.ι₀ (nxt o u)} :=
            Finset.image_injective (hG o).strictMono_piece.injective (hbe.trans (by simp))
          exact this ▸ hb
      refine ⟨⟨(P₁.ι₀ u, P₁.ι₀ (nxt o u)), hne, hf⟩, fun c hc => ?_, rfl⟩
      refine hd (iR o (e₀ c)) ⟨?_, Or.inr ⟨_, (P₁.isCoherent.triangle _ _ _ hc).2.2.2, ?_⟩⟩
      · rw [show d.1.1 = _ from congrArg Prod.fst hd₁, show d.1.2 = _ from congrArg Prod.snd hd₁]
        exact (hG o).positive_piece _ _ _ hc
      · rw [show d.1.1 = _ from congrArg Prod.fst hd₁, show d.1.2 = _ from congrArg Prod.snd hd₁]
        simp only [Finset.image_insert]
        rfl
    obtain ⟨d, hd, hd₁⟩ := hstep o
    obtain ⟨d', hd', hd₁'⟩ := hstep o₀
    refine P₁.strictMono₀.injective ?_
    have := P₁.isCoherent.freeUnique d d' hd hd' (by rw [hd₁, hd₁'])
    rw [this, hd₁'] at hd₁
    exact ((Prod.ext_iff.1 hd₁).2).symm
  exact heq ▸ hnxt o

section Insertions

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- **The insertions onto a kept piece**, along the letters of the middle curve, and the square
of every replacement under which the parts and the rims agree. -/
theorem exists_keptInsertions [Nonempty A₁.Letter] (htb : ∀ j, tb (mk j) = P₁.ι₁ (B₁.mark j))
    (RS : SurfaceTriangulation false h.bendIn (B₁.sum A₁.reverse).point)
    (hRS : RS.triangulation = P₁.T)
    (hG : ∀ o, IsKeptGluing P₁ R e₀ bot Tb tb mk (T o) (ιA o) (G o) (e o) (iR o)) :
    ∃ (c : Fin RS.triangulation.numVertices → Fin P₁.T.numVertices)
      (W : ∀ o, DiscClosure
        (bandComplex (G o).triangulation.complex.toPreAbstractSimplicialComplex
          (imageUnion (T o).triangulation.complex.toPreAbstractSimplicialComplex
            P₁.T.complex.toPreAbstractSimplicialComplex (e o) (iR o ∘ e₀))
          (e o ∘ ιA o) ((iR o ∘ e₀) ∘ P₁.ι₀) A₁.letter ∅)
        (bandOrientation (G o).triangulation.complex.toPreAbstractSimplicialComplex
          {s | (G o).triangulation.IsPositiveOrdering (glue (S' o) h).orientation s}
          (imageUnion (T o).triangulation.complex.toPreAbstractSimplicialComplex
            P₁.T.complex.toPreAbstractSimplicialComplex (e o) (iR o ∘ e₀))
          (e o ∘ ιA o) ((iR o ∘ e₀) ∘ P₁.ι₀) A₁.letter ∅)
        (bandMarked (G o).marked (e o ∘ ιA o) ((iR o ∘ e₀) ∘ P₁.ι₀) A₁.mark ∅))
      (ins : ∀ o (Y : B₁.Letter ⊕ {j : A₁.Letter // j ∉ (∅ : Set A₁.Letter)} × Bool → Center C),
        (∀ q, Y (rimDisc q false) ⊗ Y (rimDisc q true) ⟶ 𝟙_ (Center C)) →
          ((W o).space k Y →ₗ[k] (G o).closure.space k (Y ∘ Sum.inl))),
      (∀ o, IsDisjointUnion (W o) (T o).closure RS.closure (e o) ((iR o ∘ e₀) ∘ c)
        (fun q => rimDisc q true) (Sum.elim (fun x => Sum.inl x) fun q => rimDisc q false)) ∧
      (∀ o, IsInsertion.{s} k ⟨r.1, r.2.1⟩ (W o) (G o).closure (fun q => rimDisc q true)
        (fun q => rimDisc q false) Sum.inl (ins o)) ∧
      ∀ (o o' : σ) {nS nS' mW mM : ℕ} {ιS : Type} {KS : PreAbstractSimplicialComplex (Fin nS)}
        {PS : Set (Fin 3 → Fin nS)} {vS : ιS → Fin nS}
        {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
        {vS' : ιS → Fin nS'} {SS : DiscClosure KS PS vS} {SS' : DiscClosure KS' PS' vS'}
        {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
        {X : RelativeComplex SS SS' LW QW}
        {f : Fin nS → Fin (G o).triangulation.numVertices}
        {f' : Fin nS' → Fin (G o').triangulation.numVertices}
        {q₁ : Fin (G o).triangulation.numVertices → Fin mM}
        {q₁' : Fin (G o').triangulation.numVertices → Fin mM} {g : Fin mW → Fin mM}
        {M' : PreAbstractSimplicialComplex (Fin mM)}
        (_ : IsBandedReplacement KS KS' f f' q₁ q₁'
          (G o).triangulation.complex.toPreAbstractSimplicialComplex
          {s | (G o).triangulation.IsPositiveOrdering (glue (S' o) h).orientation s}
          (imageUnion (T o).triangulation.complex.toPreAbstractSimplicialComplex
            P₁.T.complex.toPreAbstractSimplicialComplex (e o) (iR o ∘ e₀))
          (e o ∘ ιA o) ((iR o ∘ e₀) ∘ P₁.ι₀)
          (G o').triangulation.complex.toPreAbstractSimplicialComplex
          {s | (G o').triangulation.IsPositiveOrdering (glue (S' o') h).orientation s}
          (imageUnion (T o').triangulation.complex.toPreAbstractSimplicialComplex
            P₁.T.complex.toPreAbstractSimplicialComplex (e o') (iR o' ∘ e₀))
          (e o' ∘ ιA o') ((iR o' ∘ e₀) ∘ P₁.ι₀))
        (hrep : IsReplacement X (G o).closure (G o').closure M' f f' q₁ q₁' g),
        ∃ (M₀ : PreAbstractSimplicialComplex (Fin mM))
          (h₀ : IsReplacement X (W o) (W o') M₀ f f' q₁ q₁' g),
          ∀ Y π, hrep.partialMap k (Y ∘ Sum.inl) r D ∘ₗ ins o Y π =
            ins o' Y π ∘ₗ h₀.partialMap k Y r D := by
  obtain ⟨c, hc⟩ := exists_keptUnion (e₀ := e₀) (bot := bot) htb RS hRS
  choose W hW using fun o => hc (hG o)
  obtain ⟨nxt, hband⟩ := exists_isBanded_kept hG
  obtain ⟨Q, _, q, ins, hins, hsq⟩ := exists_insertions.{s} hband (v := fun o => (G o).marked)
    A₁.letter_mark k r D W fun o => (G o).closure
  refine ⟨c, W, fun o Y π => ins o Y (fun x => π (q x)), hW, fun o => ?_,
    fun o o' nS nS' mW mM ιS KS PS vS KS' PS' vS' SS SS' LW QW X f f' q₁ q₁' g M' hb hrep => ?_⟩
  · have hr := (hins o).reindex q.symm
    have hA : (fun x => rimDisc (ι := B₁.Letter) (q x) true) ∘ q.symm = fun i => rimDisc i true :=
      funext fun i => congrArg (rimDisc · true) (q.apply_symm_apply i)
    refine ⟨hr.injective, fun Y π => (hins o).projector_comp Y _, fun g π π' hg =>
      (hins o).natural g _ _ fun x => hg (q x), fun {I} _ _ z₁ z₂ π hglue Y Y' ha hb hY => ?_⟩
    have key := hr.bijOn z₁ z₂ π hglue Y Y' (fun l i => (congrArg (Y l) (congrFun hA i)).trans
      (ha l i)) (fun l i => (congrArg (Y l) (congrArg (rimDisc · false)
        (q.apply_symm_apply i))).trans (hb l i)) hY
    refine key.congr fun x _ => Finset.sum_congr rfl fun l _ => ?_
    refine congrArg (fun p => spaceCast k _ (hY l) (ins o (Y l) p (x l))) (funext fun z => ?_)
    obtain ⟨i, rfl⟩ := q.symm.surjective z
    rw [Equiv.piCongrLeft_apply_apply]
    have : ∀ {a b : A₁.Letter} (hab : a = b)
        (h₁ : Y l (rimDisc a true) = z₁ (l b)) (h₂ : Y l (rimDisc a false) = z₂ (l b)),
        castPairing h₁ h₂ (π (l b)) = castPairing (ha l a) (hb l a) (π (l a)) := by
      rintro a b rfl h₁ h₂
      rfl
    exact this (q.apply_symm_apply i) _ _
  · obtain ⟨M₀, h₀, H⟩ := hsq o o' hb hrep
    exact ⟨M₀, h₀, fun Y π => H Y _⟩

open Classical in
/-- **Without letters in the middle** the identities are the insertions. -/
theorem exists_keptInsertions_of_isEmpty [IsEmpty A₁.Letter]
    (htb : ∀ j, tb (mk j) = P₁.ι₁ (B₁.mark j))
    (RS : SurfaceTriangulation false h.bendIn (B₁.sum A₁.reverse).point)
    (hRS : RS.triangulation = P₁.T)
    (hG : ∀ o, IsKeptGluing P₁ R e₀ bot Tb tb mk (T o) (ιA o) (G o) (e o) (iR o)) :
    ∃ (c : Fin RS.triangulation.numVertices → Fin P₁.T.numVertices)
      (j₁ : A₁.Letter → B₁.Letter) (j₂ : B₁.Letter ⊕ A₁.Letter → B₁.Letter),
      (∀ x, j₂ (Sum.inl x) = x) ∧
      (∀ o, IsDisjointUnion (G o).closure (T o).closure RS.closure (e o) ((iR o ∘ e₀) ∘ c)
        j₁ j₂) ∧
      ∀ o, IsInsertion.{s} k ⟨r.1, r.2.1⟩ (G o).closure (G o).closure j₁
        (fun q => j₂ (Sum.inr q)) id fun (_ : B₁.Letter → Center C) _ => LinearMap.id := by
  obtain ⟨c, hc⟩ := exists_keptUnion_of_isEmpty (e₀ := e₀) (bot := bot) htb RS hRS
  exact ⟨c, isEmptyElim, Sum.elim id fun q : A₁.Letter => isEmptyElim q, fun _ => rfl,
    fun o => hc (hG o), fun o => isInsertion_id k ⟨r.1, r.2.1⟩ (G o).closure _ _⟩

end Insertions

end TuraevViro.Surfaces
