/-
Glued pieces of moved pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedMove
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionRelabel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CurveIso
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedMoved

/-!
# Gluing commutes with moving

When the two parts of a prism piece are moved along a correspondence of the middle curves which
keeps the order on each component, the glued surface moves with them and the glued vector of
moved vectors is the moved glued vector.

## Main results

* `Piece.IsPrismPiece.exists_moved`: **gluing commutes with moving.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision TuraevViro.Surfaces PreAbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces

/-- A bijection of vertices that carries the points along a map does so in barycentric
coordinates. -/
theorem point_map_of_equiv {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {T : TriangulationB X} {T' : TriangulationB X'} {σ : Fin T.numVertices ≃ Fin T'.numVertices}
    {φ : X → X'}
    (h : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ u, (y' : Fin T'.numVertices → ℝ) (σ u) = (y : Fin T.numVertices → ℝ) u) →
        T'.toHomeomorph y' = φ (T.toHomeomorph y))
    (x : stdSimplex ℝ (Fin T.numVertices))
    (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
    (hy : (stdSimplex.map σ x : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization) :
    T'.toHomeomorph ⟨_, hy⟩ = φ (T.toHomeomorph ⟨_, hx⟩) :=
  h ⟨_, hx⟩ ⟨_, hy⟩ fun u => by
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact (Finset.sum_eq_single u (fun b hb hne => absurd
      (σ.injective (Finset.mem_filter.1 hb).2) hne) (by simp))

/-- A map of vertices over an orientation-preserving diffeomorphism keeps positive orderings. -/
theorem isPositiveOrderingOver_map {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 2) W] [ChartedSpace (EuclideanHalfSpace 2) W']
    [IsManifold (𝓡∂ 2) ∞ W] [IsManifold (𝓡∂ 2) ∞ W'] {o : Manifold.Orientation (𝓡∂ 2) W}
    {o' : Manifold.Orientation (𝓡∂ 2) W'} (Φ : W ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W') (hΦ : o.Preserves o' Φ)
    {T : TriangulationB W} {T' : TriangulationB W'}
    {σ : Fin T.numVertices → Fin T'.numVertices} (hσ : Function.Injective σ)
    (hf : ∀ s ∈ T.faces, s.image σ ∈ T'.faces)
    (hpt : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hy : (stdSimplex.map σ x : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization),
      T'.toHomeomorph ⟨_, hy⟩ = Φ (T.toHomeomorph ⟨_, hx⟩))
    {s : Fin 3 → Fin T.numVertices} (h : T.IsPositiveOrderingOver o id s) :
    T'.IsPositiveOrderingOver o' id (σ ∘ s) :=
  isPositiveOrderingOver_of_lift (π := id) (π₁ := id) (φ := Φ) (Φ := Φ) hσ hf hpt
    (fun _ => rfl) (fun w _ => ⟨Φ.mdifferentiable (by simp) w, hΦ w⟩) h

variable {n n' : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {O : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {O' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} {S : DiscClosure K O v}
  {S' : DiscClosure K' O' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}

/-- A relabelling carries the marked vertices. -/
theorem IsRelabelling.marked_map (h : IsRelabelling S S' σ e) (a : ι) : v' (e a) = σ (v a) :=
  (S'.vert_discBase (e a)).symm.trans ((congrArg Prod.fst (h.discBase a)).trans
    (congrArg σ (S.vert_discBase a)))

/-- A relabelling carries the free darts. -/
theorem IsRelabelling.isFree_mapDart (h : IsRelabelling S S' σ e) (hP : IsTriangleOrder K O)
    (hP' : IsTriangleOrder K' O') {d : K.Dart} (hd : IsFree O d) : IsFree O' (h.mapDart d) := by
  obtain ⟨a, ha⟩ := (isFree_iff hP S d).1 hd
  refine (isFree_iff hP' S' _).2 ⟨e a, ?_⟩
  rw [← h.mapFaceFun_face, ha, h.mapFaceFun_inr]

section Union

variable {n₁ n₁' n₂ n₂' m m' : ℕ} {κ κ' ι₁ ι₁' ι₂ ι₂' : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin m)} {O₀ : Set (Fin 3 → Fin m)} {v₀ : κ → Fin m}
  {K₀' : PreAbstractSimplicialComplex (Fin m')} {O₀' : Set (Fin 3 → Fin m')} {v₀' : κ' → Fin m'}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {O₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {O₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁' → Fin n₁'}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {O₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₂' : PreAbstractSimplicialComplex (Fin n₂')} {O₂' : Set (Fin 3 → Fin n₂')}
  {v₂' : ι₂' → Fin n₂'}
  {U : DiscClosure K₀ O₀ v₀} {U' : DiscClosure K₀' O₀' v₀'} {S₁ : DiscClosure K₁ O₁ v₁}
  {S₁' : DiscClosure K₁' O₁' v₁'} {S₂ : DiscClosure K₂ O₂ v₂} {S₂' : DiscClosure K₂' O₂' v₂'}
  {τ : Fin m ≃ Fin m'} {d : κ ≃ κ'} {σ₁ : Fin n₁ ≃ Fin n₁'} {σ₂ : Fin n₂ ≃ Fin n₂'}
  {e₁ : ι₁ ≃ ι₁'} {e₂ : ι₂ ≃ ι₂'} {i₁ : Fin n₁ → Fin m} {i₂ : Fin n₂ → Fin m} {j₁ : ι₁ → κ}
  {j₂ : ι₂ → κ} {i₁' : Fin n₁' → Fin m'} {i₂' : Fin n₂' → Fin m'} {j₁' : ι₁' → κ'}
  {j₂' : ι₂' → κ'}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- A state read at the same colours. -/
theorem spaceCast_refl {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {O : Set (Fin 3 → Fin n)} {v : ι → Fin n} (T : DiscClosure K O v) {Y : ι → Center C}
    (h : Y = Y) (x : T.space k Y) : spaceCast k T h x = x :=
  rfl

omit [IsSpherical C] in
/-- A product vector in a union, relabelled. -/
theorem relabel_spaceUnion_tmul (hr : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
    (h : ShortProofs.TuraevViro.IsDisjointUnion U S₁ S₂ i₁ i₂ j₁ j₂)
    (h' : ShortProofs.TuraevViro.IsDisjointUnion U' S₁' S₂' i₁' i₂' j₁' j₂')
    (R : IsRelabelling U U' τ d) (R₁ : IsRelabelling S₁ S₁' σ₁ e₁)
    (R₂ : IsRelabelling S₂ S₂' σ₂ e₂)
    (hσ₁ : ∀ x, τ (i₁ x) = i₁' (σ₁ x)) (hσ₂ : ∀ x, τ (i₂ x) = i₂' (σ₂ x))
    (hd₁ : ∀ c, d (j₁ c) = j₁' (e₁ c)) (hd₂ : ∀ c, d (j₂ c) = j₂' (e₂ c)) (Z : κ' → Center C)
    (ha : (Z ∘ d) ∘ j₁ = (Z ∘ j₁') ∘ e₁) (hb : (Z ∘ d) ∘ j₂ = (Z ∘ j₂') ∘ e₂)
    (a : S₁.space k ((Z ∘ d) ∘ j₁)) (b : S₂.space k ((Z ∘ d) ∘ j₂)) :
    R.relabel k Z r (h.spaceUnion k (Z ∘ d) (a ⊗ₜ b)) =
      h'.spaceUnion k Z (R₁.relabel k (Z ∘ j₁') r (spaceCast k S₁ ha a) ⊗ₜ
        R₂.relabel k (Z ∘ j₂') r (spaceCast k S₂ hb b)) := by
  have := LinearMap.congr_fun
    (IsRelabelling.relabel_comp_spaceUnion h h' hσ₁ hσ₂ hd₁ hd₂ R R₁ R₂ k r Z hr) (a ⊗ₜ b)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul] using this

end Union

end ShortProofs.TuraevViroExtended.Pieces

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

variable {M N L M₁ N₁ L₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {E : MarkedCurve L} {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁}
  {E₁ : MarkedCurve L₁} {f : BordismB M N} {g : BordismB N L} {h : BordismB M L}
  {f₁ : BordismB M₁ N₁} {g₁ : BordismB N₁ L₁} {h₁ : BordismB M₁ L₁}
  {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h} {P₁ : Piece A₁ B₁ f₁}
  {Q₁ : Piece B₁ E₁ g₁} {R₁ : Piece A₁ E₁ h₁} {jP : f.carrier → h.carrier}
  {jQ : g.carrier → h.carrier} {jT : PrismSpace 1 N.carrier → h.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {jP₁ : f₁.carrier → h₁.carrier} {jQ₁ : g₁.carrier → h₁.carrier}
  {jT₁ : PrismSpace 1 N₁.carrier → h₁.carrier}
  {gA₁ : Fin P₁.T.numVertices → Fin R₁.T.numVertices}
  {gR₁ : Fin Q₁.T.numVertices → Fin R₁.T.numVertices}
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  {y₁ : BordismB M₁ N₁} {k₁ : f₁.carrier → y₁.carrier}
  {k₂ : (BordismB.cylinder N₁).carrier → y₁.carrier} {l₁ : y₁.carrier → h₁.carrier}
  {σP : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {σQ : Fin Q.surface.triangulation.numVertices ≃ Fin Q₁.surface.triangulation.numVertices}
  {ea : A.Letter ≃ A₁.Letter} {ee : E.Letter ≃ E₁.Letter} {φP : f.carrier → f₁.carrier}
  {φQ : g.carrier → g₁.carrier} {φB : N.carrier → N₁.carrier}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hdual : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)

variable {k r} in
/-- Two glued vectors correspond when the insertions into the unions do. -/
theorem moveVector_glue_of_ins {em : B.Letter ≃ B₁.Letter} (G : Glued.{s} k r P Q R)
    (G₁ : Glued.{s} k r P₁ Q₁ R₁)
    (RP : IsRelabelling P.surface.closure P₁.surface.closure σP (em.sumCongr ea))
    (RQ : IsRelabelling Q.surface.closure Q₁.surface.closure σQ (ee.sumCongr em))
    {ρ : Fin R.surface.triangulation.numVertices ≃ Fin R₁.surface.triangulation.numVertices}
    (S : IsRelabelling R.surface.closure R₁.surface.closure ρ (ee.sumCongr ea))
    {Y₁ : E₁.Letter → Center C} {w' w : B₁.Letter → Center C} {X₁ : A₁.Letter → Center C}
    (π : ∀ b, w' (em b) ⊗ w (em b) ⟶ 𝟙_ (Center C)) (π₁ : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hins : ∀ (hc : Glued.joinColours (Y₁ ∘ ee) (w' ∘ em) (w ∘ em) (X₁ ∘ ea) ∘ outerDisc A B E =
        (Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁) ∘ ee.sumCongr ea)
      (hy : Glued.joinColours (Y₁ ∘ ee) (w' ∘ em) (w ∘ em) (X₁ ∘ ea) ∘ rightDisc =
        (Glued.joinColours Y₁ w' w X₁ ∘ rightDisc) ∘ ee.sumCongr em)
      (hx : Glued.joinColours (Y₁ ∘ ee) (w' ∘ em) (w ∘ em) (X₁ ∘ ea) ∘ leftDisc =
        (Glued.joinColours Y₁ w' w X₁ ∘ leftDisc) ∘ em.sumCongr ea) (y) (x),
      S.relabel k (Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁) r
          (spaceCast k R.surface.closure hc (G.ins _ π (G.isUnion.spaceUnion k _ (y ⊗ₜ x)))) =
        G₁.ins _ π₁ (G₁.isUnion.spaceUnion k _
          (RQ.relabel k _ r (spaceCast k _ hy y) ⊗ₜ RP.relabel k _ r (spaceCast k _ hx x))))
    (a : P.space k r (w ∘ em) (X₁ ∘ ea)) (b : Q.space k r (Y₁ ∘ ee) (w' ∘ em)) :
    moveVector k r S (Eq.refl _) (Eq.refl _)
        (G.glue (Y₁ ∘ ee) (w' ∘ em) (w ∘ em) (X₁ ∘ ea) π a b) =
      G₁.glue Y₁ w' w X₁ π₁ (moveVector k r RP (Eq.refl _) (Eq.refl _) a)
        (moveVector k r RQ (Eq.refl _) (Eq.refl _) b) := by
  apply Subtype.ext
  rw [moveVector_apply]
  refine (IsRelabelling.coe_rangeRelabel k r S _ _).trans ?_
  change S.relabel k (Sum.elim Y₁ X₁) r (spaceCast k R.surface.closure
    (colours_sumCongr (eb := ee) (ea := ea) rfl rfl)
    (G.glue (Y₁ ∘ ee) (w' ∘ em) (w ∘ em) (X₁ ∘ ea) π a b).1) = _
  rw [G.coe_glue]
  have h1 := hins (colours_sumCongr (eb := ee) (ea := ea) rfl rfl)
    (funext fun c => by rcases c with c | c <;> rfl)
    (funext fun c => by rcases c with c | c <;> rfl)
    (spaceCast k Q.surface.closure (Glued.joinColours_right _ _ _ _) b.1)
    (spaceCast k P.surface.closure (Glued.joinColours_left _ _ _ _) a.1)
  have e : Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁ = Sum.elim Y₁ X₁ := rfl
  have h2 := (spaceCast_relabel k r S e _).symm.trans
    (congrArg (spaceCast k R₁.surface.closure e) h1)
  refine Eq.trans ?_ (h2.trans ?_)
  · exact congrArg _ ((spaceCast_spaceCast k _ _ _ _).symm)
  · refine Eq.trans ?_ (G₁.coe_glue Y₁ w' w X₁ π₁
      (moveVector k r RP (Eq.refl _) (Eq.refl _) a)
      (moveVector k r RQ (Eq.refl _) (Eq.refl _) b)).symm
    refine congrArg (fun q => G₁.ins (Glued.joinColours Y₁ w' w X₁) π₁
      (G₁.isUnion.spaceUnion k _ q))
      (congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_)
    · refine Eq.trans ?_ (spaceCast_relabel k r RQ (Glued.joinColours_right Y₁ w' w X₁) _).symm
      exact congrArg _ ((spaceCast_spaceCast k _ _ _ _).trans
        (spaceCast_spaceCast k _ _ _ _).symm)
    · refine Eq.trans ?_ (spaceCast_relabel k r RP (Glued.joinColours_left Y₁ w' w X₁) _).symm
      exact congrArg _ ((spaceCast_spaceCast k _ _ _ _).trans
        (spaceCast_spaceCast k _ _ _ _).symm)

include hdual in
set_option backward.isDefEq.respectTransparency false in
variable {k r} in
/-- Glued vectors correspond when the insertions commute with the relabelling of the unions. -/
theorem moveVector_glue_of_relabel {em : B.Letter ≃ B₁.Letter} (G : Glued.{s} k r P Q R)
    (G₁ : Glued.{s} k r P₁ Q₁ R₁)
    (RP : IsRelabelling P.surface.closure P₁.surface.closure σP (em.sumCongr ea))
    (RQ : IsRelabelling Q.surface.closure Q₁.surface.closure σQ (ee.sumCongr em))
    {ρ : Fin R.surface.triangulation.numVertices ≃ Fin R₁.surface.triangulation.numVertices}
    (S : IsRelabelling R.surface.closure R₁.surface.closure ρ (ee.sumCongr ea))
    {σ : Fin G.size ≃ Fin G₁.size} {e : JoinLetter A B E ≃ JoinLetter A₁ B₁ E₁}
    (hρR : ∀ u, σ (G.left u) = G₁.left (σQ u)) (hρA : ∀ u, σ (G.right u) = G₁.right (σP u))
    (he₁ : ∀ c, e (rightDisc c) = rightDisc (ee.sumCongr em c))
    (he₂ : ∀ c, e (leftDisc c) = leftDisc (em.sumCongr ea c))
    (RU : IsRelabelling G.closure G₁.closure σ e)
    {Y : E.Letter → Center C} {z' z : B.Letter → Center C} {X : A.Letter → Center C}
    {Y₁ : E₁.Letter → Center C} {w' w : B₁.Letter → Center C} {X₁ : A₁.Letter → Center C}
    (hY : Y = Y₁ ∘ ee) (hz' : z' = w' ∘ em) (hz : z = w ∘ em) (hX : X = X₁ ∘ ea)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (π₁ : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hπ : ∀ b, π b = castPairing (congrFun hz b) (congrFun hz' b) (π₁ (em b)))
    (hJ : Glued.joinColours Y z' z X = Glued.joinColours Y₁ w' w X₁ ∘ e)
    (hins : ∀ (π₀ : ∀ j, (Glued.joinColours Y₁ w' w X₁ ∘ e) (inSide A B E j) ⊗
          (Glued.joinColours Y₁ w' w X₁ ∘ e) (outSide A B E j) ⟶ 𝟙_ (Center C)),
      (∀ j, HEq (π₀ j) (π₁ (em j))) → ∀ (hc : (Glued.joinColours Y₁ w' w X₁ ∘ e) ∘ outerDisc A B E =
        (Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁) ∘ ee.sumCongr ea) (q),
      S.relabel k (Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁) r
          (spaceCast k R.surface.closure hc (G.ins _ π₀ q)) =
        G₁.ins _ π₁ (RU.relabel k (Glued.joinColours Y₁ w' w X₁) r q))
    (a : P.space k r z X) (b : Q.space k r Y z') :
    moveVector k r S hY hX (G.glue Y z' z X π a b) =
      G₁.glue Y₁ w' w X₁ π₁ (moveVector k r RP hz hX a) (moveVector k r RQ hY hz' b) := by
  subst hY hz' hz hX
  obtain rfl : π = fun j => π₁ (em j) := funext fun j => (hπ j).trans
    ((congrArg (· ≫ π₁ (em j)) (eqToHom_refl _ _)).trans (Category.id_comp _))
  refine moveVector_glue_of_ins G G₁ RP RQ S (fun j => π₁ (em j)) π₁ (fun hc hy hx y x => ?_) a b
  have key : ∀ (J₀ : JoinLetter A B E → Center C) (h₀ : J₀ = Glued.joinColours Y₁ w' w X₁ ∘ e)
      (π₀ : ∀ j, J₀ (inSide A B E j) ⊗ J₀ (outSide A B E j) ⟶ 𝟙_ (Center C))
      (_ : ∀ j, HEq (π₀ j) (π₁ (em j))) (hc : J₀ ∘ outerDisc A B E =
        (Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁) ∘ ee.sumCongr ea)
      (hy : J₀ ∘ rightDisc = (Glued.joinColours Y₁ w' w X₁ ∘ rightDisc) ∘ ee.sumCongr em)
      (hx : J₀ ∘ leftDisc = (Glued.joinColours Y₁ w' w X₁ ∘ leftDisc) ∘ em.sumCongr ea)
      (y : Q.surface.closure.space k (J₀ ∘ rightDisc))
      (x : P.surface.closure.space k (J₀ ∘ leftDisc)),
      S.relabel k (Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁) r
          (spaceCast k R.surface.closure hc (G.ins J₀ π₀ (G.isUnion.spaceUnion k J₀ (y ⊗ₜ x)))) =
        G₁.ins _ π₁ (G₁.isUnion.spaceUnion k _
          (RQ.relabel k _ r (spaceCast k _ hy y) ⊗ₜ RP.relabel k _ r (spaceCast k _ hx x))) := by
    rintro _ rfl π₀ hπ₀ hc hy hx y x
    exact (hins π₀ hπ₀ hc _).trans (congrArg _ (relabel_spaceUnion_tmul k r hdual
      G.isUnion G₁.isUnion RU RQ RP hρR hρA he₁ he₂ _ hy hx y x))
  exact key _ hJ (fun j => π₁ (em j)) (fun j => HEq.rfl) hc hy hx y x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
-- the glued vectors are compared through the unions and the bands
open Classical in
/-- The glued vectors of relabelled banded surfaces correspond. -/
theorem moveVector_glue (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
    (hR₁ : IsPrismPiece R₁ P₁ Q₁ jP₁ jQ₁ jT₁ gA₁ gR₁)
    (hK₁ : BordismB.IsGluing f₁ (BordismB.cylinder N₁) y₁ k₁ k₂)
    (hK₂ : BordismB.IsGluing y₁ g₁ h₁ l₁ jQ₁) (hjP₁ : jP₁ = l₁ ∘ k₁)
    (cB : MarkedCurve.Correspondence B B₁ φB)
    (hmono : ∀ u w, B.letter u = B.letter w → u < w → cB.ends.e u < cB.ends.e w)
    (RP : IsRelabelling P.surface.closure P₁.surface.closure σP (cB.letters.sumCongr ea))
    (RQ : IsRelabelling Q.surface.closure Q₁.surface.closure σQ (ee.sumCongr cB.letters))
    {ρ : Fin R.surface.triangulation.numVertices ≃ Fin R₁.surface.triangulation.numVertices}
    (S : IsRelabelling R.surface.closure R₁.surface.closure ρ (ee.sumCongr ea))
    (hρA : ∀ u, ρ (P.surfaceMap R gA u) = P₁.surfaceMap R₁ gA₁ (σP u))
    (hρR : ∀ u, ρ (Q.surfaceMap R gR u) = Q₁.surfaceMap R₁ gR₁ (σQ u))
    (hA : ∀ u, (P₁.surfaceMap R₁ gA₁ ∘ P₁.outVertex) (cB.ends.e u) =
      ρ ((P.surfaceMap R gA ∘ P.outVertex) u))
    (hB : ∀ u, (Q₁.surfaceMap R₁ gR₁ ∘ Q₁.inVertex) (cB.ends.e u) =
      ρ ((Q.surfaceMap R gR ∘ Q.inVertex) u))
    (hnxt : ∀ u, cB.ends.e (Q.inSuccessor u) = Q₁.inSuccessor (cB.ends.e u))
    (hfaces : ∀ s, s.image ρ ∈ R₁.surface.triangulation.faces ↔
      s ∈ R.surface.triangulation.faces)
    (hK₀ : ∀ s, s.image ρ ∈
      (imageUnion P₁.complex Q₁.complex (P₁.surfaceMap R₁ gA₁) (Q₁.surfaceMap R₁ gR₁)).faces ↔
      s ∈ (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR)).faces)
    (hpos : ∀ a b c, ![ρ a, ρ b, ρ c] ∈ R₁.orderings ↔ ![a, b, c] ∈ R.orderings)
    (hmarked : ∀ c, R₁.surface.marked (ee.sumCongr ea c) = ρ (R.surface.marked c))
    {Y : E.Letter → Center C} {z' z : B.Letter → Center C} {X : A.Letter → Center C}
    {Y₁ : E₁.Letter → Center C} {w' w : B₁.Letter → Center C} {X₁ : A₁.Letter → Center C}
    (hY : Y = Y₁ ∘ ee) (hz' : z' = w' ∘ cB.letters) (hz : z = w ∘ cB.letters) (hX : X = X₁ ∘ ea)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (π₁ : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (hπ : ∀ b, π b = castPairing (congrFun hz b) (congrFun hz' b) (π₁ (cB.letters b)))
    (a : P.space k r z X) (b : Q.space k r Y z') :
    moveVector k r S hY hX ((hR.glued.{s} hG₁ hG₂ hjP k r hdual).glue Y z' z X π a b) =
      (hR₁.glued.{s} hK₁ hK₂ hjP₁ k r hdual).glue Y₁ w' w X₁ π₁
        (moveVector k r RP hz hX a) (moveVector k r RQ hY hz' b) := by
  let e : JoinLetter A B E ≃ JoinLetter A₁ B₁ E₁ := IsBanded.discMove (ee.sumCongr ea) cB.letters
    (S := (∅ : Set B.Letter)) (S' := (∅ : Set B₁.Letter)) fun _ => Iff.rfl
  have he₁ : ∀ c, e (rightDisc c) = rightDisc (ee.sumCongr cB.letters c) := by
    rintro (c | c) <;> rfl
  have he₂ : ∀ c, e (leftDisc c) = leftDisc (cB.letters.sumCongr ea c) := by
    rintro (c | c) <;> rfl
  have RU : IsRelabelling (hR.glued.{s} hG₁ hG₂ hjP k r hdual).closure
      (hR₁.glued.{s} hK₁ hK₂ hjP₁ k r hdual).closure ρ e :=
    IsRelabelling.union (hR.glued.{s} hG₁ hG₂ hjP k r hdual).isUnion
      (hR₁.glued.{s} hK₁ hK₂ hjP₁ k r hdual).isUnion hρR hρA he₁ he₂ RQ RP
  have hJ : Glued.joinColours Y z' z X = Glued.joinColours Y₁ w' w X₁ ∘ e := by
    subst hY hz' hz hX
    exact funext fun c => by rcases c with (c | c) | ⟨j, _ | _⟩ <;> rfl
  have hins := fun q => IsBanded.relabel_insertion (f := cB.letters) (g := ee.sumCongr ea) hA hB
    cB.letter_eq (hR.banded_inSuccessor hG₁ hG₂ hjP) (hR₁.banded_inSuccessor hK₁ hK₂ hjP₁)
    hfaces hK₀ hpos hmarked cB.mark_eq k r B.letter_mark B₁.letter_mark
    R.surface.closure R₁.surface.closure (hR.partClosure hG₁ hG₂ hjP)
    (hR₁.partClosure hK₁ hK₂ hjP₁) _ _
    (fun j => isShapeOf_bandShape Q.inSuccessor (B.mark j)) _ _
    (fun j => isShapeOf_bandShape Q₁.inSuccessor (B₁.mark j)) hdual hnxt hmono S RU
    (Glued.joinColours Y₁ w' w X₁) π₁ q
  refine moveVector_glue_of_relabel hdual (hR.glued.{s} hG₁ hG₂ hjP k r hdual)
    (hR₁.glued.{s} hK₁ hK₂ hjP₁ k r hdual) RP RQ S hρR hρA he₁ he₂ RU hY hz' hz hX
    π π₁ hπ hJ (fun π₀ hπ₀ hc q => ?_) a b
  obtain rfl : π₀ = fun j => π₁ (cB.letters j) := funext fun j => eq_of_heq (hπ₀ j)
  refine (congrArg (S.relabel k (Glued.joinColours Y₁ w' w X₁ ∘ outerDisc A₁ B₁ E₁) r)
    (spaceCast_refl k R.surface.closure rfl
      ((hR.glued.{s} hG₁ hG₂ hjP k r hdual).ins (Glued.joinColours Y₁ w' w X₁ ∘ e)
        (fun j => π₁ (cB.letters j)) q))).trans ?_
  have hq := hins q
  unfold glued outerDisc
  dsimp only
  -- the two sides agree up to instances; full unfolding of the relabellings is expensive
  with_reducible_and_instances exact hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
-- the glued vectors are compared through the unions and the bands, deep in their definitions
/-- **Gluing commutes with moving.** The parts move by `σP` and `σQ` over `φP` and `φQ`, their
middle curves by one correspondence which keeps the order on each component, and the glued
surfaces by `Φ`. -/
theorem exists_moved (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
    (hR₁ : IsPrismPiece R₁ P₁ Q₁ jP₁ jQ₁ jT₁ gA₁ gR₁)
    (hK₁ : BordismB.IsGluing f₁ (BordismB.cylinder N₁) y₁ k₁ k₂)
    (hK₂ : BordismB.IsGluing y₁ g₁ h₁ l₁ jQ₁) (hjP₁ : jP₁ = l₁ ∘ k₁)
    (cB : MarkedCurve.Correspondence B B₁ φB)
    (hmono : ∀ u w, B.letter u = B.letter w → u < w → cB.ends.e u < cB.ends.e w)
    (RP : IsRelabelling P.surface.closure P₁.surface.closure σP (cB.letters.sumCongr ea))
    (hPfaces : ∀ s, s.image σP ∈ P₁.surface.triangulation.faces ↔
      s ∈ P.surface.triangulation.faces)
    (hPpt : ∀ (x : P.surface.triangulation.complex.stdRealization)
      (x' : P₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin P₁.surface.triangulation.numVertices → ℝ) (σP u) =
        (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P₁.surface.triangulation.toHomeomorph x' = φP (P.surface.triangulation.toHomeomorph x))
    (RQ : IsRelabelling Q.surface.closure Q₁.surface.closure σQ (ee.sumCongr cB.letters))
    (hQfaces : ∀ s, s.image σQ ∈ Q₁.surface.triangulation.faces ↔
      s ∈ Q.surface.triangulation.faces)
    (hQpt : ∀ (x : Q.surface.triangulation.complex.stdRealization)
      (x' : Q₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Q₁.surface.triangulation.numVertices → ℝ) (σQ u) =
        (x : Fin Q.surface.triangulation.numVertices → ℝ) u) →
      Q₁.surface.triangulation.toHomeomorph x' = φQ (Q.surface.triangulation.toHomeomorph x))
    (hσP : ∀ u, σP (P.outVertex u) = P₁.outVertex (cB.ends.e u))
    (hσQ : ∀ u, σQ (Q.inVertex u) = Q₁.inVertex (cB.ends.e u))
    (Φ : h.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ h₁.carrier)
    (hΦ : h.orientation.Preserves h₁.orientation Φ)
    (hΦP : ∀ p, Φ (jP p) = jP₁ (φP p)) (hΦQ : ∀ p, Φ (jQ p) = jQ₁ (φQ p))
    (hΦT : ∀ t p, Φ (jT (toPrismSpace 1 N.carrier (t, p))) =
      jT₁ (toPrismSpace 1 N₁.carrier (t, φB p))) :
    ∃ (ρ : Fin R.surface.triangulation.numVertices ≃ Fin R₁.surface.triangulation.numVertices)
      (S : IsRelabelling R.surface.closure R₁.surface.closure ρ (ee.sumCongr ea)),
      (∀ s, s.image ρ ∈ R₁.surface.triangulation.faces ↔ s ∈ R.surface.triangulation.faces) ∧
      (∀ (x : R.surface.triangulation.complex.stdRealization)
        (x' : R₁.surface.triangulation.complex.stdRealization),
        (∀ u, (x' : Fin R₁.surface.triangulation.numVertices → ℝ) (ρ u) =
          (x : Fin R.surface.triangulation.numVertices → ℝ) u) →
        R₁.surface.triangulation.toHomeomorph x' = Φ (R.surface.triangulation.toHomeomorph x)) ∧
      (∀ u, ρ (P.surfaceMap R gA u) = P₁.surfaceMap R₁ gA₁ (σP u)) ∧
      (∀ u, ρ (Q.surfaceMap R gR u) = Q₁.surfaceMap R₁ gR₁ (σQ u)) ∧
      ∀ {Y : E.Letter → Center C} {z' z : B.Letter → Center C} {X : A.Letter → Center C}
        {Y₁ : E₁.Letter → Center C} {w' w : B₁.Letter → Center C} {X₁ : A₁.Letter → Center C}
        (hY : Y = Y₁ ∘ ee) (hz' : z' = w' ∘ cB.letters) (hz : z = w ∘ cB.letters)
        (hX : X = X₁ ∘ ea) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
        (π₁ : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
        (_ : ∀ b, π b = castPairing (congrFun hz b) (congrFun hz' b) (π₁ (cB.letters b)))
        (a : P.space k r z X) (b : Q.space k r Y z'),
        moveVector k r S hY hX
            ((hR.glued.{s} hG₁ hG₂ hjP k r hdual).glue Y z' z X π a b) =
          (hR₁.glued.{s} hK₁ hK₂ hjP₁ k r hdual).glue Y₁ w' w X₁ π₁
            (moveVector k r RP hz hX a) (moveVector k r RQ hY hz' b) := by
  classical
  have hp := hR.isPrismGlued
  have hp₁ := hR₁.isPrismGlued
  obtain ⟨ρ, hρA, hρR, hfaces, hpt⟩ := hp₁.exists_equiv hp σP σQ cB.ends.e
    (fun u => (hσP u).symm) (fun u => (hσQ u).symm) hPfaces hQfaces cB.ends.mem_iff
    (fun t ht u hu w hw huw => huw.eq_or_lt.elim (fun e => (congrArg cB.ends.e e).le) fun hlt =>
      (hmono u w (B.letter_eq u w (B.triangulation.down_closed _ ht _
        (by simp [Finset.insert_subset_iff, Finset.mem_coe.1 hu, Finset.mem_coe.1 hw])
        (Finset.insert_nonempty _ _))) hlt).le)
    (point_map_of_equiv hPpt) (point_map_of_equiv hQpt) (point_map_of_equiv cB.ends.apply)
    hΦP hΦQ hΦT
  have hc : IsTriangleOrder R.complex R.orderings :=
    ⟨R.isCoherent_surface.rotate, R.isCoherent_surface.triangle, R.isCoherent_surface.positive,
      R.isCoherent_surface.asymm⟩
  have hc₁ : IsTriangleOrder R₁.complex R₁.orderings :=
    ⟨R₁.isCoherent_surface.rotate, R₁.isCoherent_surface.triangle,
      R₁.isCoherent_surface.positive, R₁.isCoherent_surface.asymm⟩
  -- orientations
  have hfwd : ∀ a b c, ![a, b, c] ∈ R.orderings → ![ρ a, ρ b, ρ c] ∈ R₁.orderings :=
    fun a b c hpos => by
      have hp' := isPositiveOrderingOver_map Φ (o := orientBy false h.bendIn.orientation)
        (o' := orientBy false h₁.bendIn.orientation) hΦ ρ.injective (fun s hs => (hfaces s).2 hs)
        hpt hpos
      exact Set.mem_of_eq_of_mem (funext fun i => by fin_cases i <;> rfl)
        (show _ ∈ R₁.orderings from hp')
  have hpos : ∀ a b c, ![ρ a, ρ b, ρ c] ∈ R₁.orderings ↔ ![a, b, c] ∈ R.orderings :=
    fun a b c => ⟨fun h' => by
      obtain ⟨-, -, -, hf⟩ := R₁.isCoherent_surface.triangle _ _ _ h'
      rw [show ({ρ a, ρ b, ρ c} : Finset _) = ({a, b, c} : Finset _).image ρ by simp] at hf
      exact (orientation_iff_of_map R₁.isCoherent_surface R.isCoherent_surface hfwd
        ((hfaces _).1 hf)).1 h', hfwd a b c⟩
  have hpair : ∀ a b, a ≠ b →
      (({ρ a, ρ b} : Finset _) ∈ R₁.complex.faces ↔ {a, b} ∈ R.complex.faces) := fun a b _ => by
    rw [show ({ρ a, ρ b} : Finset _) = ({a, b} : Finset _).image ρ by simp]
    exact hfaces _
  have hmarked : ∀ c, R₁.surface.marked (ee.sumCongr ea c) = ρ (R.surface.marked c) := by
    rintro (c | c)
    · refine ((R₁.marked_out (ee c)).trans (hR₁.outVertex_eq _)).trans (Eq.symm ?_)
      refine ((congrArg ρ ((R.marked_out c).trans (hR.outVertex_eq _))).trans (hρR _)).trans
        (congrArg (Q₁.surfaceMap R₁ gR₁) ?_)
      exact ((congrArg σQ (Q.marked_out c)).symm.trans (RQ.marked_map (Sum.inl c)).symm).trans
        (Q₁.marked_out (ee c))
    · refine ((R₁.marked_in (ea c)).trans (hR₁.inVertex_eq _)).trans (Eq.symm ?_)
      refine ((congrArg ρ ((R.marked_in c).trans (hR.inVertex_eq _))).trans (hρA _)).trans
        (congrArg (P₁.surfaceMap R₁ gA₁) ?_)
      exact ((congrArg σP (P.marked_in c)).symm.trans (RP.marked_map (Sum.inr c)).symm).trans
        (P₁.marked_in (ea c))
  have S : IsRelabelling R.surface.closure R₁.surface.closure ρ (ee.sumCongr ea) :=
    isRelabelling_of_iff hc hc₁ ρ _ hpair hpos hmarked
  -- the banded surfaces
  have hb := hR.banded_inSuccessor hG₁ hG₂ hjP
  have hb₁ := hR₁.banded_inSuccessor hK₁ hK₂ hjP₁
  have hK₀ : ∀ s, s.image ρ ∈
      (imageUnion P₁.complex Q₁.complex (P₁.surfaceMap R₁ gA₁) (Q₁.surfaceMap R₁ gR₁)).faces ↔
      s ∈ (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR)).faces := by
    refine fun s => or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨t, ht, hts⟩
      refine ⟨t.image σP.symm, (hPfaces _).1 (by simpa [Finset.image_image] using ht),
        Finset.image_injective ρ.injective ?_⟩
      rw [← hts, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ =>
        (hρA _).trans (congrArg _ (σP.apply_symm_apply x))
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t.image σP, (hPfaces t).2 ht, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => (hρA x).symm
    · rintro ⟨t, ht, hts⟩
      refine ⟨t.image σQ.symm, (hQfaces _).1 (by simpa [Finset.image_image] using ht),
        Finset.image_injective ρ.injective ?_⟩
      rw [← hts, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ =>
        (hρR _).trans (congrArg _ (σQ.apply_symm_apply x))
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t.image σQ, (hQfaces t).2 ht, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => (hρR x).symm
  have hA : ∀ u, (P₁.surfaceMap R₁ gA₁ ∘ P₁.outVertex) (cB.ends.e u) =
      ρ ((P.surfaceMap R gA ∘ P.outVertex) u) := fun u =>
    (congrArg _ (hσP u).symm).trans (hρA _).symm
  have hB : ∀ u, (Q₁.surfaceMap R₁ gR₁ ∘ Q₁.inVertex) (cB.ends.e u) =
      ρ ((Q.surfaceMap R gR ∘ Q.inVertex) u) := fun u =>
    (congrArg _ (hσQ u).symm).trans (hρR _).symm
  have hnxt : ∀ u, cB.ends.e (Q.inSuccessor u) = Q₁.inSuccessor (cB.ends.e u) := by
    have hsucc := Q₁.isRim_inVertex.successor_unique Q₁.isCoherent_surface
      (nxt := cB.ends.e.permCongr Q.inSuccessor) (nxt' := Q₁.inSuccessor)
      (fun w => by
        obtain ⟨u, rfl⟩ := cB.ends.e.surjective w
        obtain ⟨d, hd, hdu⟩ := Q.free_inSuccessor u
        refine ⟨RQ.mapDart d, RQ.isFree_mapDart
          ⟨Q.isCoherent_surface.rotate, Q.isCoherent_surface.triangle,
            Q.isCoherent_surface.positive, Q.isCoherent_surface.asymm⟩
          ⟨Q₁.isCoherent_surface.rotate, Q₁.isCoherent_surface.triangle,
            Q₁.isCoherent_surface.positive, Q₁.isCoherent_surface.asymm⟩ hd, ?_⟩
        show (σQ d.1.1, σQ d.1.2) = _
        rw [hdu, hσQ, hσQ, Equiv.permCongr_apply, Equiv.symm_apply_apply])
      Q₁.free_inSuccessor
    intro u
    rw [← hsucc, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  refine ⟨ρ, S, hfaces, fun x x' hx => ?_, hρA, hρR, ?_⟩
  · obtain ⟨x, hx₀⟩ := x
    obtain ⟨x', hx₁⟩ := x'
    have e : (stdSimplex.map ρ
        (⟨x, R.surface.triangulation.complex.realization_subset_stdSimplex hx₀⟩ :
          stdSimplex ℝ _) : Fin R₁.surface.triangulation.numVertices → ℝ) = x' := funext fun w => by
      obtain ⟨u, rfl⟩ := ρ.surjective w
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rw [Finset.sum_eq_single u (fun b hb hne => absurd
        (ρ.injective (Finset.mem_filter.1 hb).2) hne) (by simp)]
      exact (hx u).symm
    subst e
    exact hpt _ hx₀ hx₁
  exact fun hY hz' hz hX π π₁ hπ a b => moveVector_glue k r hdual hR hG₁ hG₂ hjP hR₁ hK₁ hK₂ hjP₁
    cB hmono RP RQ S hρA hρR hA hB hnxt hfaces hK₀ hpos hmarked hY hz' hz hX π π₁ hπ a b

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

end
