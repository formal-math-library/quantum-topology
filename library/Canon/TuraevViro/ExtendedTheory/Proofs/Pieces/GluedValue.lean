/-
The value of glued isomorphisms on glued states.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Carried
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedIdentity

/-!
# The value of glued isomorphisms

The isomorphism glued from isomorphisms of two bordisms carries the parts of a glued piece, so its
value on a glued state is the glued state of the values of the two.

## Main results

* `Piece.IsPrismPiece.exists_value_glue_carried`: the value into the carried pieces.
* `Piece.IsPrismPiece.value_glue`: **the value into any glued piece.**
-/

universe s w v u

open CategoryTheory hiding SimpleClass Injective
open Set Function MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TwoBordism (Class)
open ShortProofs.TuraevViro (eq_of_toHomeomorph_vertex)

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g : BordismB M N} {P : Piece A B f} {Q : Piece A B g}

/-- A correspondence over an isomorphism carries the vertices of the outgoing curve to
themselves. -/
theorem map_outVertex (q : CollarDiffeo f g)
    {τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices}
    (hpt : ∀ (y : P.surface.triangulation.complex.stdRealization)
      (y' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph y' =
        (bendInDiffeo q).toDiffeomorph (P.surface.triangulation.toHomeomorph y))
    (u : Fin B.triangulation.numVertices) : τ (P.outVertex u) = Q.outVertex u := by
  obtain ⟨ε, hε, ho⟩ := q.outCollar
  refine eq_of_toHomeomorph_vertex ((hpt (P.surface.triangulation.complex.vertex (P.outVertex u))
    (Q.surface.triangulation.complex.vertex (τ (P.outVertex u))) fun v => ?_).trans ?_)
  · classical
    simp only [AbstractSimplicialComplex.coe_vertex, Pi.single_apply, τ.injective.eq_iff]
  · rw [Q.toHomeomorph_outVertex, P.toHomeomorph_outVertex]
    exact ho (Manifold.halfLineMk 0, _) (lt_of_eq_of_lt (max_self 0) hε)

/-- A correspondence over an isomorphism carries the vertices of the incoming curve to
themselves. -/
theorem map_inVertex (q : CollarDiffeo f g)
    {τ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices}
    (hpt : ∀ (y : P.surface.triangulation.complex.stdRealization)
      (y' : Q.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin Q.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
      Q.surface.triangulation.toHomeomorph y' =
        (bendInDiffeo q).toDiffeomorph (P.surface.triangulation.toHomeomorph y))
    (u : Fin A.triangulation.numVertices) : τ (P.inVertex u) = Q.inVertex u := by
  obtain ⟨ε, hε, hi⟩ := q.inCollar
  refine eq_of_toHomeomorph_vertex ((hpt (P.surface.triangulation.complex.vertex (P.inVertex u))
    (Q.surface.triangulation.complex.vertex (τ (P.inVertex u))) fun v => ?_).trans ?_)
  · classical
    simp only [AbstractSimplicialComplex.coe_vertex, Pi.single_apply, τ.injective.eq_iff]
  · rw [Q.toHomeomorph_inVertex, P.toHomeomorph_inVertex]
    exact hi (Manifold.halfLineMk 0, _) (lt_of_eq_of_lt (max_self 0) hε)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})

/-- Moving along the identity of the letters is the relabelling. -/
theorem coe_moveVector_refl
    {σ : Fin P.surface.triangulation.numVertices ≃ Fin Q.surface.triangulation.numVertices}
    (S : IsRelabelling P.surface.closure Q.surface.closure σ
      ((Equiv.refl B.Letter).sumCongr (Equiv.refl A.Letter)))
    (h : IsRelabelling P.surface.closure Q.surface.closure σ (Equiv.refl _))
    (Y : B.Letter → Center C) (X : A.Letter → Center C) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    (moveVector k ⟨r.1, r.2.1⟩ S (Y := Y) (X := X) rfl rfl x).1 =
      h.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩ x.1 := by
  have key : ∀ (e : (B.sum A.reverse).Letter ≃ (B.sum A.reverse).Letter) (_ : e = Equiv.refl _)
      (S : IsRelabelling P.surface.closure Q.surface.closure σ e)
      (hc : Sum.elim Y X = Sum.elim Y X ∘ e),
      (S.rangeRelabel k ⟨r.1, r.2.1⟩ (Sum.elim Y X)
        (rangeCast k P.surface.closure ⟨r.1, r.2.1⟩ hc x)).1 =
        h.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩ x.1 := by
    rintro e rfl S hc
    rfl
  exact key _ (Equiv.ext fun c => by rcases c with c | c <;> rfl) S (colours_sumCongr rfl rfl)

namespace IsPrismPiece

variable {L : BordismB.ClosedOrientedManifold 1} {E : MarkedCurve L} {g₁ g₁' : BordismB N L}
  {h h' : BordismB M L} {f' : BordismB M N} {Q₁ : Piece B E g₁} {R : Piece A E h}
  {jP : f.carrier → h.carrier} {jQ : g₁.carrier → h.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier} {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q₁.T.numVertices → Fin R.T.numVertices}
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  {y' : BordismB M N} {i₁' : f'.carrier → y'.carrier}
  {i₂' : (BordismB.cylinder N).carrier → y'.carrier} {j₁' : y'.carrier → h'.carrier}
  {jP' : f'.carrier → h'.carrier} {jQ' : g₁'.carrier → h'.carrier}
  {jT' : PrismSpace 1 N.carrier → h'.carrier}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

set_option maxHeartbeats 1000000 in
-- the glued pieces of the two sides are compared through their surfaces
/-- **The value of a glued isomorphism into carried pieces** glues the values of the two. -/
theorem exists_value_glue_carried (hR : IsPrismPiece R P Q₁ jP jQ jT gA gR)
    (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (hG₂ : BordismB.IsGluing y g₁ h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
    (hG₁' : BordismB.IsGluing f' (BordismB.cylinder N) y' i₁' i₂')
    (hG₂' : BordismB.IsGluing y' g₁' h' j₁' jQ') (hjP' : jP' = j₁' ∘ i₁')
    (hjT' : jT' = j₁' ∘ i₂')
    (q₁ : CollarDiffeo f f') (q₂ : CollarDiffeo g₁ g₁') (Φ : CollarDiffeo h h')
    (hΦP : ∀ p, Φ (jP p) = jP' (q₁ p)) (hΦQ : ∀ p, Φ (jQ p) = jQ' (q₂ p))
    (hΦT : ∀ p, Φ (jT p) = jT' p) (hD₀ : D.1 ≠ 0) :
    ∃ (P' : Piece A B f') (Q' : Piece B E g₁') (R' : Piece A E h')
      (gA' : Fin P'.T.numVertices → Fin R'.T.numVertices)
      (gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices)
      (hR' : IsPrismPiece R' P' Q' jP' jQ' jT' gA' gR'),
      ∀ (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (X : A.Letter → Center C)
        (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (a : P.space k ⟨r.1, r.2.1⟩ z X)
        (b : Q₁.space k ⟨r.1, r.2.1⟩ Y z'),
        R.value k r D R' Y X (Class.ofDiffeo Φ)
            ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π a b) =
          (hR'.glued.{s} hG₁' hG₂' hjP' k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π
            (P.value k r D P' z X (Class.ofDiffeo q₁) a)
            (Q₁.value k r D Q' Y z' (Class.ofDiffeo q₂) b) := by
  obtain ⟨P', τP, RP, hPf, hPp, hPv⟩ := P.exists_carried k r D q₁
  obtain ⟨Q', τQ, RQ, hQf, hQp, hQv⟩ := Q₁.exists_carried k r D q₂
  obtain ⟨R', gA', gR', hR'⟩ : ∃ R' gA' gR', IsPrismPiece R' P' Q' jP' jQ' jT' gA' gR' := by
    subst hjP' hjT'
    exact exists_isPrismPiece hG₁' hG₂' P' Q'
  refine ⟨P', Q', R', gA', gR', hR', fun Y z' z X π a b => ?_⟩
  have hrefl : ∀ {α β : Type}, (Equiv.refl (α ⊕ β)) = (Equiv.refl α).sumCongr (Equiv.refl β) :=
    Equiv.ext fun c => by rcases c with c | c <;> rfl
  have RP' := hrefl (α := B.Letter) (β := A.Letter) ▸ RP
  have RQ' := hrefl (α := E.Letter) (β := B.Letter) ▸ RQ
  obtain ⟨ρ, S, hf, hp, -, -, hmove⟩ := hR.exists_moved.{s} (φP := q₁.toDiffeomorph)
    (φQ := q₂.toDiffeomorph) (ea := Equiv.refl A.Letter) (ee := Equiv.refl E.Letter)
    (σP := τP) (σQ := τQ) k ⟨r.1, r.2.1⟩ r.2.2.1
    hG₁ hG₂ hjP hR' hG₁' hG₂' hjP' (MarkedCurve.Correspondence.refl B) (fun _ _ _ h => h)
    RP' hPf hPp RQ' hQf hQp (map_outVertex q₁ hPp) (map_inVertex q₂ hQp)
    Φ.toDiffeomorph Φ.preserves hΦP hΦQ fun t p =>
      hΦT (toPrismSpace 1 N.carrier (t, p))
  have S' : IsRelabelling R.surface.closure R'.surface.closure ρ (Equiv.refl _) :=
    (hrefl (α := E.Letter) (β := A.Letter)).symm ▸ S
  have hval : ∀ x : R.space k ⟨r.1, r.2.1⟩ Y X,
      R.value k r D R' Y X (Class.ofDiffeo Φ) x =
        moveVector k ⟨r.1, r.2.1⟩ S rfl rfl x := fun x => Subtype.ext
    ((coe_value_ofDiffeo_eq_relabel k r D R R' Y X hD₀ Φ S' hf hp x).trans
      (coe_moveVector_refl k r S S' Y X x).symm)
  refine (hval _).trans ((hmove (Y := Y) (z' := z') (z := z) (X := X) (Y₁ := Y) (w' := z')
    (w := z) (X₁ := X) rfl rfl rfl rfl π π (fun _ => (Category.id_comp _).symm) a b).trans ?_)
  refine congrArg₂ (fun u v => (hR'.glued.{s} hG₁' hG₂' hjP' k ⟨r.1, r.2.1⟩ r.2.2.1).glue
    Y z' z X π u v) (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (coe_moveVector_refl k r RP' RP z X a).trans (hPv z X hD₀ a).symm
  · exact (coe_moveVector_refl k r RQ' RQ Y z' b).trans (hQv Y z' hD₀ b).symm

set_option maxHeartbeats 1000000 in
-- the glued pieces of the four stages are compared through their surfaces
/-- **The value of a glued isomorphism on a glued state** is the glued state of the values. -/
theorem value_glue {P' : Piece A B f'} {Q' : Piece B E g₁'} {R' : Piece A E h'}
    {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
    (hR : IsPrismPiece R P Q₁ jP jQ jT gA gR)
    (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (hG₂ : BordismB.IsGluing y g₁ h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
    (hR' : IsPrismPiece R' P' Q' jP' jQ' jT' gA' gR')
    (hG₁' : BordismB.IsGluing f' (BordismB.cylinder N) y' i₁' i₂')
    (hG₂' : BordismB.IsGluing y' g₁' h' j₁' jQ') (hjP' : jP' = j₁' ∘ i₁')
    (hjT' : jT' = j₁' ∘ i₂')
    (q₁ : CollarDiffeo f f') (q₂ : CollarDiffeo g₁ g₁') (Φ : CollarDiffeo h h')
    (hΦP : ∀ p, Φ (jP p) = jP' (q₁ p)) (hΦQ : ∀ p, Φ (jQ p) = jQ' (q₂ p))
    (hΦT : ∀ p, Φ (jT p) = jT' p) (hD₀ : D.1 ≠ 0)
    (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (a : P.space k ⟨r.1, r.2.1⟩ z X)
    (b : Q₁.space k ⟨r.1, r.2.1⟩ Y z') :
    R.value k r D R' Y X (Class.ofDiffeo Φ)
        ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π a b) =
      (hR'.glued.{s} hG₁' hG₂' hjP' k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π
        (P.value k r D P' z X (Class.ofDiffeo q₁) a)
        (Q₁.value k r D Q' Y z' (Class.ofDiffeo q₂) b) := by
  obtain ⟨P'', Q'', R'', gA'', gR'', hR'', e⟩ :=
    exists_value_glue_carried.{s} k r D hR hG₁ hG₂ hjP hG₁' hG₂' hjP' hjT' q₁ q₂ Φ hΦP hΦQ hΦT hD₀
  obtain ⟨R₃, gA₃, gR₃, hR₃⟩ : ∃ R₃ gA₃ gR₃, IsPrismPiece R₃ P' Q'' jP' jQ' jT' gA₃ gR₃ := by
    subst hjP' hjT'
    exact exists_isPrismPiece hG₁' hG₂' P' Q''
  have e₁ : R.value k r D R' Y X (Class.ofDiffeo Φ)
        ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π a b) =
      R₃.value k r D R' Y X (Class.id h') (R''.value k r D R₃ Y X (Class.id h')
        (R.value k r D R'' Y X (Class.ofDiffeo Φ)
          ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π a b))) := by
    rw [← Class.ofDiffeo_refl, value_comp k r D R R'' R₃ Y X hD₀,
      value_comp k r D R R₃ R' Y X hD₀,
      show (Φ.trans (CollarDiffeo.refl h')).trans (CollarDiffeo.refl h') = Φ from
        CollarDiffeo.ext fun _ => rfl]
  have e₂ : ∀ {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
      {f f' : BordismB M N} (P : Piece A B f) (P₁ P₂ : Piece A B f') (q : CollarDiffeo f f')
      (Y : B.Letter → Center C) (X : A.Letter → Center C) (x : P.space k ⟨r.1, r.2.1⟩ Y X),
      P₁.value k r D P₂ Y X (Class.id f') (P.value k r D P₁ Y X (Class.ofDiffeo q) x) =
        P.value k r D P₂ Y X (Class.ofDiffeo q) x := fun P P₁ P₂ q Y X x => by
    rw [← Class.ofDiffeo_refl, value_comp k r D P P₁ P₂ Y X hD₀,
      show q.trans (CollarDiffeo.refl _) = q from CollarDiffeo.ext fun _ => rfl]
  rw [e₁, e Y z' z X π a b]
  refine (congrArg (R₃.value k r D R' Y X (Class.id h'))
    (value_glue_left.{s} k r D hD₀ hG₁' hG₂' hjP' hjT' Y z' z X π hR'' hR₃ _ _)).trans
    ((value_glue_right.{s} k r D hD₀ hG₁' hG₂' hjP' hjT' Y z' z X π hR₃ hR' _ _).trans ?_)
  rw [e₂, e₂]

end IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
