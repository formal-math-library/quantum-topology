/-
The values of pants after the half twist of a piece.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PantsValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidPantsExchange
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceBraid

/-!
# The law of the braiding on a piece of pants

Let a piece of a standard pair of pants be read on a surface cut through the circles and the
arcs of the braiding, and moved by the identity to the pants with exchanged legs.  When the value
of the half twist on `x` is the moved `w`, the values of pants of `w`, with the colours of the
legs exchanged, are those of `x` followed by the braiding.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.pantsValue_eq_comp_braiding`: **the law.**
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory TensorCat StringNet BordismB DefectTQFT
open TuraevViro TuraevViro.Surfaces
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)
open ShortProofs.TuraevViro (rangeValue)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} {n : ℕ} {hN : 3 ≤ n + 1}
  {hN' : 2 < n + 1} {γ : Fin 3 → ℝ → W.bendIn.carrier}
  {U : SurfaceTriangulation false W.bendIn ((steppedCircle (n + 1) hN).sum
    ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).reverse).point}
  {φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices} {z : Fin U.triangulation.numVertices → ℂ}
  {Q : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  {P : Piece ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
    (steppedCircle (n + 1) hN) W}
  {E : TwoBordism W.bendIn W.bendIn} {K : CobordismTriangulation E P.surface U}

set_option maxHeartbeats 800000 in
-- the spaces of pieces are unfolded to those of their surfaces
open Classical in
/-- **The law of the braiding on a piece of pants.** -/
theorem Piece.pantsValue_eq_comp_braiding (h : IsStandardPants W ι) (hD₀ : D.1 ≠ 0)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    (hU : U.IsChordFree ∧ IsCutThrough U pantsLoops γ (n + 1) φ v ∧
      (∀ i i' a, a < n + 1 → (v i a < v i (a + 1) ↔ v i' a < v i' (a + 1))) ∧
      IsStraight U.triangulation z ∧
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
        (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔
          0 < area z a b c)) ∧
      IsBraidOrdered z hN' φ v)
    (hE : Class.mk E = Class.id W.bendIn)
    (hQ : ∀ a, (Q 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
      (Q 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
      (Q 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
      (Q 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (Q 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
      (Q 5 a).1 = (v 2 a, v 2 (a + 1)))
    {T : CollarDiffeo W (W.readIn legSwap)} {hp : ℂ → ℂ} (hh : IsPlanarHalfTwist (-1) hp)
    (hT : ∀ x, ι (T.toDiffeomorph x) = hp (ι x))
    {P' : Piece ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN))
      (steppedCircle (n + 1) hN) (W.readIn legSwap)}
    {τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices}
    (RP : IsRelabelling P.surface.closure P'.surface.closure τ
      ((Equiv.refl (steppedCircle (n + 1) hN).Letter).sumCongr
        (Equiv.sumComm (steppedCircle (n + 1) hN).Letter (steppedCircle (n + 1) hN).Letter)))
    (hPfaces : ∀ s, s.image τ ∈ P'.surface.triangulation.faces ↔
      s ∈ P.surface.triangulation.faces)
    (hPpt : ∀ (y : P.surface.triangulation.complex.stdRealization)
      (y' : P'.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin P'.surface.triangulation.numVertices → ℝ) (τ u) =
        (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P'.surface.triangulation.toHomeomorph y' = P.surface.triangulation.toHomeomorph y)
    (hdisc : ∀ i, ∀ d ∈ walk P.surface.closure.toMap (P.surface.closure.base.1 (Sum.inr i)),
      (d.1.2 < d.1.1 ↔ τ d.1.2 < τ d.1.1))
    (Y : (steppedCircle (n + 1) hN).Letter → Center C)
    (X X' : ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).Letter → Center C)
    (hX : X' = X ∘ Equiv.sumComm (steppedCircle (n + 1) hN).Letter
      (steppedCircle (n + 1) hN).Letter)
    {y L R : DrinfeldCenter C} (hy : (Y ⟨⟩ : DrinfeldCenter C) = y)
    (hL : (X (Sum.inl ⟨⟩) : DrinfeldCenter C) = L) (hR : (X (Sum.inr ⟨⟩) : DrinfeldCenter C) = R)
    (hy' : (Sum.elim Y X' (pantsLetters.symm 0) : DrinfeldCenter C) = y)
    (hL' : (Sum.elim Y X' (pantsLetters.symm 1) : DrinfeldCenter C) = R)
    (hR' : (Sum.elim Y X' (pantsLetters.symm 2) : DrinfeldCenter C) = L)
    {Φ : LinearMap.range (U.closure.projector k (Sum.elim Y X) ⟨r.1, r.2.1⟩) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R))}
    (hΦ : IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure (Sum.elim Y X) (spineEdges U φ v {0, 1})
      (fun i => Q (![4, 3, 1, 2, 0] i)) (pantsLetters.symm 0) (pantsLetters.symm 1)
      (pantsLetters.symm 2) (eqToIso hy) (eqToIso hL) (eqToIso hR) Φ)
    {Φ₂ : LinearMap.range (U.closure.projector k (Sum.elim Y X') ⟨r.1, r.2.1⟩) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (R ⊗ L))}
    (hΦ₂ : IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure (Sum.elim Y X') (spineEdges U φ v {0, 1})
      (fun i => Q (![4, 3, 1, 2, 0] i)) (pantsLetters.symm 0) (pantsLetters.symm 1)
      (pantsLetters.symm 2) (eqToIso hy') (eqToIso hL') (eqToIso hR') Φ₂)
    (x : P.space k ⟨r.1, r.2.1⟩ Y X) (w : P.space k ⟨r.1, r.2.1⟩ Y X')
    (hw : moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RP (Y := Y) (X := X) rfl hX w =
      P.value k r D P' Y X (Class.ofDiffeo T) x) :
    Φ₂ (rangeValue k r D K (Sum.elim Y X') w) =
      Φ (rangeValue k r D K (Sum.elim Y X) x) ≫ (y ◁ (β_ L R).hom) := by
  subst hy hL hR hX
  obtain ⟨hfree, hcut, halike, hstr, hP, hord⟩ := hU
  have hκ : (W.readIn legSwap).IsPlanarEmbedding ι := h.1
  obtain ⟨L₀, G, hLo, hL, hfix, hG, hbij, h0, hcirc, h1⟩ :=
    exists_braidMotion h T hh (κ := ι) hT
  have hq : ∀ x, ((steppedCircle (n + 1) hN).sum ((steppedCircle (n + 1) hN).sum
      (steppedCircle (n + 1) hN)).reverse).point x = pantsLoops (pantsLetters x) 0 := by
    have h1 : (1 : Circle) = Circle.exp (2 * Real.pi * 0) := by rw [mul_zero, Circle.exp_zero]
    rintro (_ | _ | _)
    exacts [congrArg Sum.inl h1, congrArg (fun y => Sum.inr (Sum.inl y)) h1,
      congrArg (fun y => Sum.inr (Sum.inr y)) h1]
  obtain ⟨J, U'', τ', hrel, ⟨-, hJι, -⟩, ⟨hfaces, hpt⟩, ⟨φ'', v'', hcut''⟩, hlaw⟩ :=
    hord.exists_pantsValue_exchange h hκ h.2.1 r D hD₀ hfree (bendInDiffeo T) L₀ hLo hL hfix G hG
      hbij h0 hcirc h1 pantsLetters hq hγ hends hcut hstr hP halike hQ (Sum.elim Y X) _ _ _ hΦ
  have hε : (pantsLetters.trans (Equiv.swap 1 2)).trans pantsLetters.symm =
      (Equiv.refl (steppedCircle (n + 1) hN).Letter).sumCongr
        (Equiv.sumComm (steppedCircle (n + 1) hN).Letter (steppedCircle (n + 1) hN).Letter) :=
    Equiv.ext fun x => by rcases x with _ | _ | _ <;> rfl
  have hpt' : ∀ (y : U.triangulation.complex.stdRealization)
      (y' : U''.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin U''.triangulation.numVertices → ℝ) (τ' u) =
        (y : Fin U.triangulation.numVertices → ℝ) u) →
      U''.triangulation.toHomeomorph y' = U.triangulation.toHomeomorph y := fun y y' hy =>
    (hpt y y' hy).trans (h.1.1 (hJι _))
  have hrel' := hε ▸ hrel
  obtain ⟨Wc, K', hWc, hstep⟩ := P.exists_relabel_symm_map r D P' T RP hPfaces hPpt hdisc hfree
    (P.agreeOnCircles_of_cutThrough isCircleLoops_pantsLoops n.succ_pos (isSteppedAlong_pants hN)
      hcut) hrel' hfaces hpt'
    (P'.agreeOnCircles_of_cutThrough isCircleLoops_pantsLoops n.succ_pos (isSteppedAlong_pants hN)
      hcut'') hD₀ Y X hE K
  have hcol : Sum.elim Y (X ∘ Equiv.sumComm (steppedCircle (n + 1) hN).Letter
      (steppedCircle (n + 1) hN).Letter) = Sum.elim Y X ∘
        ((pantsLetters.trans (Equiv.swap 1 2)).trans pantsLetters.symm) := by
    rw [hε]
    exact funext fun x => by cases x <;> rfl
  have key : ∀ (Z : (steppedCircle (n + 1) hN).Letter ⊕
        ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).Letter → Center C)
      (hZ : Z = Sum.elim Y X ∘ ((pantsLetters.trans (Equiv.swap 1 2)).trans pantsLetters.symm))
      (hy₀ : (Z (pantsLetters.symm 0) : DrinfeldCenter C) = Y ⟨⟩)
      (hL₀ : (Z (pantsLetters.symm 1) : DrinfeldCenter C) = X (Sum.inr ⟨⟩))
      (hR₀ : (Z (pantsLetters.symm 2) : DrinfeldCenter C) = X (Sum.inl ⟨⟩))
      (Ψ : LinearMap.range (U.closure.projector k Z ⟨r.1, r.2.1⟩) →ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ (Y ⟨⟩ : DrinfeldCenter C) ⊗
          ((X (Sum.inr ⟨⟩) : DrinfeldCenter C) ⊗ (X (Sum.inl ⟨⟩) : DrinfeldCenter C)))),
      IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure Z (spineEdges U φ v {0, 1})
        (fun i => Q (![4, 3, 1, 2, 0] i)) (pantsLetters.symm 0) (pantsLetters.symm 1)
        (pantsLetters.symm 2) (eqToIso hy₀) (eqToIso hL₀) (eqToIso hR₀) Ψ →
      ∀ w' : LinearMap.range (P.surface.closure.projector k Z ⟨r.1, r.2.1⟩),
        (hrel.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩).symm
            (K'.relative.map k (Sum.elim Y X) r D (rangeValue k r D K (Sum.elim Y X) x).1) =
          (rangeValue k r D K _ (rangeCast k P.surface.closure ⟨r.1, r.2.1⟩ hZ w')).1 →
        Ψ (rangeValue k r D K Z w') = Φ (rangeValue k r D K (Sum.elim Y X) x) ≫
          ((Y ⟨⟩ : DrinfeldCenter C) ◁ (β_ (X (Sum.inl ⟨⟩) : DrinfeldCenter C)
            (X (Sum.inr ⟨⟩) : DrinfeldCenter C)).hom) := by
    intro Z hZ
    subst hZ
    intro hy₀ hL₀ hR₀ Ψ hΨ w' hw'
    refine hlaw (Φ₂ := Ψ) ?_ Wc hWc K' _ _ hw'.symm
    refine cast ?_ hΨ
    have htrans : ∀ {A₁ A₂ A₃ : DrinfeldCenter C} (p : A₁ = A₂) (q : A₂ = A₃) (o : A₁ = A₃),
        eqToIso o = eqToIso p ≪≫ eqToIso q := fun p q _ => by
      subst p q
      rw [eqToIso_refl, Iso.refl_trans]
    congr 1 <;> exact htrans _ _ _
  refine key _ hcol hy' hL' hR' Φ₂ hΦ₂ w ?_
  have hgen : ∀ (e : (steppedCircle (n + 1) hN).Letter ⊕
        ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).Letter ≃
      (steppedCircle (n + 1) hN).Letter ⊕
        ((steppedCircle (n + 1) hN).sum (steppedCircle (n + 1) hN)).Letter)
      (he : (pantsLetters.trans (Equiv.swap 1 2)).trans pantsLetters.symm = e)
      (h' : IsRelabelling U.closure U''.closure τ' e) (hc),
      (h'.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩).symm
          (K'.relative.map k (Sum.elim Y X) r D (rangeValue k r D K (Sum.elim Y X) x).1) =
        (rangeValue k r D K _ (rangeCast k P.surface.closure ⟨r.1, r.2.1⟩ hc w)).1 →
      (hrel.relabel k (Sum.elim Y X) ⟨r.1, r.2.1⟩).symm
          (K'.relative.map k (Sum.elim Y X) r D (rangeValue k r D K (Sum.elim Y X) x).1) =
        (rangeValue k r D K _ (rangeCast k P.surface.closure ⟨r.1, r.2.1⟩ hcol w)).1 := by
    intro e he h' hc hs
    subst he
    exact hs
  exact hgen _ hε hrel' _ (hstep x w hw)

end ShortProofs.TuraevViroExtended.Pieces

end
