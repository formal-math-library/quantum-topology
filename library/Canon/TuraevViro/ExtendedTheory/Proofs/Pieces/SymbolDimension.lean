/-
The dimension of the values of pieces of structure symbols.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.AnnuliDim
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SymbolPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.IdentityColours

/-!
# The values of pieces of structure symbols

A piece of a union of tubes has a line of values at simple colours which agree along every tube,
those of the incoming letters dualised, and none otherwise.  The value of a structure symbol and
that of its inverse are such unions, the tubes joining the letters as the symbol does.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_circlesProd`: the circles of a word.
* `Piece.finrank_space_tubes`: the values of a union of tubes.
* `Piece.finrank_space_symbol`, `Piece.finrank_space_symbolInv`: the values of the pieces of the
  symbols.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory TensorCat BordismB TuraevViro
open BordismPresentation.Surfaces (circles)
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- The circles of a word are copies of the circle, numbered by the letters of its curve. -/
theorem exists_circlesProd {A₀ : MarkedCurve circle} [Unique A₀.Letter] : ∀ w : FreeMonoidalCategory PUnit.{1},
    ∃ (n : ℕ) (h : (circles w).carrier ≃ₜ Fin n × Circle) (ρ : (wordCurve A₀ w).Letter ≃ Fin n),
      ∀ j, (h ((wordCurve A₀ w).point j)).1 = ρ j
  | .of _ => by
    let _ : Unique (wordCurve A₀ (.of PUnit.unit)).Letter := ‹Unique A₀.Letter›
    exact ⟨1, (Homeomorph.uniqueProd (Fin 1) Circle).symm, Equiv.ofUnique _ _,
      fun j => Subsingleton.elim _ _⟩
  | .unit => ⟨0, @Homeomorph.empty _ _ _ _ (⟨fun x => (x : Empty).elim⟩) ⟨fun x => x.1.elim0⟩,
      @Equiv.equivOfIsEmpty _ _ ⟨fun j => PEmpty.elim j⟩ _, fun j => PEmpty.elim j⟩
  | .tensor a b => by
    obtain ⟨n, h, ρ, hρ⟩ := exists_circlesProd (A₀ := A₀) a
    obtain ⟨m, h', ρ', hρ'⟩ := exists_circlesProd (A₀ := A₀) b
    refine ⟨n + m, (h.sumCongr h').trans (Homeomorph.sumProdDistrib.symm.trans
      ((finSumFinEquiv.toHomeomorphOfDiscrete).prodCongr (Homeomorph.refl _))),
      (Equiv.sumCongr ρ ρ').trans finSumFinEquiv, ?_⟩
    rintro (j | j)
    · exact congrArg (fun q => finSumFinEquiv (Sum.inl q)) (hρ j)
    · exact congrArg (fun q => finSumFinEquiv (Sum.inr q)) (hρ' j)

namespace Piece

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N}

open Classical in
include hdim in
/-- **The values of a union of tubes.** -/
theorem finrank_space_tubes (P : Piece A B f) {n : ℕ} (e : f.carrier ≃ₜ Fin n × (Circle × I))
    (ρ : A.Letter ≃ Fin n) (τ : B.Letter ≃ Fin n)
    (hρ : ∀ j, (e (f.inEnd (A.point j))).1 = ρ j) (hτ : ∀ j, (e (f.outEnd (B.point j))).1 = τ j)
    (z : B.Letter → TensorCat.SimpleClass (DrinfeldCenter C))
    (w : A.Letter → TensorCat.SimpleClass (DrinfeldCenter C)) :
    Module.finrank k (P.space k r (fun j => ((z j).out : DrinfeldCenter C))
      (fun j => (HasRightDual.rightDual (w j).out : DrinfeldCenter C))) =
      if z ∘ τ.symm = w ∘ ρ.symm then 1 else 0 := by
  obtain ⟨c, hc, hconn, hmark, hχ⟩ := TuraevViro.Surfaces.exists_annuliColour P.surface e
  have hι : Fintype.card (B.sum A.reverse).Letter = 2 * n := by
    refine (Fintype.card_congr (show (B.sum A.reverse).Letter ≃ Fin n ⊕ Fin n from
      Equiv.sumCongr τ ρ)).trans ?_
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [hι] at hχ
  push_cast at hχ
  have h0 : (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
    Subtype.ext (PiLp.ext fun i => by simp [Manifold.halfLineMk])
  rw [h0] at hmark
  let W : (B.sum A.reverse).Letter → DrinfeldCenter C := Sum.elim (fun j => (z j).out)
    fun j => (HasRightDual.rightDual (w j).out : DrinfeldCenter C)
  refine Eq.trans ?_ (finrank_range_annuli k hdim r n P.surface.closure c
    (fun j => Sum.inl (τ.symm j)) (fun j => Sum.inr (ρ.symm j)) ?_ hc hconn (fun j => ?_)
    (fun j => ?_) hχ.ge (z ∘ τ.symm) (w ∘ ρ.symm) W (fun _ => rfl) (fun _ => rfl))
  · refine congrArg (fun Y => Module.finrank k (LinearMap.range (P.surface.closure.projector k Y r)))
      (funext fun j => ?_)
    rcases j with j | j <;> rfl
  · exact (congrArg Function.Bijective (funext fun j => by cases j <;> rfl)).mp
      (Equiv.sumCongr τ.symm ρ.symm).bijective
  · exact (hmark (Sum.inl (τ.symm j))).trans ((hτ (τ.symm j)).trans (τ.apply_symm_apply j))
  · exact (hmark (Sum.inr (ρ.symm j))).trans ((hρ (ρ.symm j)).trans (ρ.apply_symm_apply j))

variable {A₀ : MarkedCurve circle} [Unique A₀.Letter] {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)

omit [Unique A₀.Letter] in
/-- The marked points correspond along a symbol. -/
theorem symbolEquiv_point (j : (wordCurve A₀ a).Letter) :
    symbolEquiv x ((wordCurve A₀ a).point j) =
      (wordCurve A₀ b).point ((symbolCorrespondence x).letters j) := by
  cases x
  · rfl
  · rcases j with (j | j) | j <;> rfl
  · rcases j with j | j
    · exact PEmpty.elim j
    · rfl
  · rfl
  · rcases j with j | j <;> rfl

open Classical in
include hdim in
/-- **The values of a piece of a structure symbol.** -/
theorem finrank_space_symbol (P : Piece (wordCurve A₀ a) (wordCurve A₀ b)
      ((BordismBicat 1).evalSymbolHom (fun _ : PUnit.{1} => circle) x))
    (z : (wordCurve A₀ b).Letter → TensorCat.SimpleClass (DrinfeldCenter C))
    (w : (wordCurve A₀ a).Letter → TensorCat.SimpleClass (DrinfeldCenter C)) :
    Module.finrank k (P.space k r (fun j => ((z j).out : DrinfeldCenter C))
      (fun j => (HasRightDual.rightDual (w j).out : DrinfeldCenter C))) =
      if z ∘ (symbolCorrespondence x).letters = w then 1 else 0 := by
  obtain ⟨n, h, ρ, hρ⟩ := exists_circlesProd (A₀ := A₀) a
  let e₀ : (BordismB.cylinder (circles a)).carrier ≃ₜ Fin n × (Circle × I) :=
    (BordismB.cylinderDiffeomorph (circles a)).toHomeomorph.trans
      (((Homeomorph.prodComm _ _).trans (h.prodCongr (Homeomorph.refl I))).trans
        (Homeomorph.prodAssoc (Fin n) Circle I))
  have key : ∀ (f' : BordismB (circles a) (circles b))
      (g : (BordismB.cylinder (circles a)).carrier ≃ₜ f'.carrier)
      (_ : ∀ p, g ((BordismB.cylinder (circles a)).inEnd p) = f'.inEnd p)
      (_ : ∀ p, g ((BordismB.cylinder (circles a)).outEnd ((symbolEquiv x).symm p)) = f'.outEnd p)
      (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f'),
      Module.finrank k (P.space k r (fun j => ((z j).out : DrinfeldCenter C))
        (fun j => (HasRightDual.rightDual (w j).out : DrinfeldCenter C))) =
        if z ∘ (symbolCorrespondence x).letters = w then 1 else 0 := by
    intro f' g hin hout P
    refine (P.finrank_space_tubes k hdim r (g.symm.trans e₀) ρ
      ((symbolCorrespondence x).letters.symm.trans ρ) (fun j => ?_) (fun j => ?_) z w).trans ?_
    · rw [Homeomorph.trans_apply, ← hin, Homeomorph.symm_apply_apply]
      exact hρ j
    · obtain ⟨i, rfl⟩ := (symbolCorrespondence x).letters.surjective j
      rw [Homeomorph.trans_apply, ← hout, ← symbolEquiv_point, Equiv.symm_apply_apply,
        Homeomorph.symm_apply_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hρ i
    · refine if_congr ⟨fun e => funext fun i => ?_, fun e => funext fun i => ?_⟩ rfl rfl
      · simpa using congrFun e (ρ i)
      · simpa using congrFun e (ρ.symm i)
  cases x <;> exact key _ (Homeomorph.refl _) (fun _ => rfl) (fun _ => rfl) P

open Classical in
include hdim in
/-- **The values of a piece of the inverse of a structure symbol.** -/
theorem finrank_space_symbolInv (P : Piece (wordCurve A₀ b) (wordCurve A₀ a)
      ((BordismBicat 1).evalSymbolInv (fun _ : PUnit.{1} => circle) (fun _ => 𝟙 _) x))
    (z : (wordCurve A₀ a).Letter → TensorCat.SimpleClass (DrinfeldCenter C))
    (w : (wordCurve A₀ b).Letter → TensorCat.SimpleClass (DrinfeldCenter C)) :
    Module.finrank k (P.space k r (fun j => ((z j).out : DrinfeldCenter C))
      (fun j => (HasRightDual.rightDual (w j).out : DrinfeldCenter C))) =
      if w ∘ (symbolCorrespondence x).letters = z then 1 else 0 := by
  obtain ⟨n, h, ρ, hρ⟩ := exists_circlesProd (A₀ := A₀) b
  let e₀ : (BordismB.cylinder (circles b)).carrier ≃ₜ Fin n × (Circle × I) :=
    (BordismB.cylinderDiffeomorph (circles b)).toHomeomorph.trans
      (((Homeomorph.prodComm _ _).trans (h.prodCongr (Homeomorph.refl I))).trans
        (Homeomorph.prodAssoc (Fin n) Circle I))
  have key : ∀ (f' : BordismB (circles b) (circles a))
      (g : (BordismB.cylinder (circles b)).carrier ≃ₜ f'.carrier)
      (_ : ∀ p, g ((BordismB.cylinder (circles b)).inEnd p) = f'.inEnd p)
      (_ : ∀ p, g ((BordismB.cylinder (circles b)).outEnd (symbolEquiv x p)) = f'.outEnd p)
      (P : Piece (wordCurve A₀ b) (wordCurve A₀ a) f'),
      Module.finrank k (P.space k r (fun j => ((z j).out : DrinfeldCenter C))
        (fun j => (HasRightDual.rightDual (w j).out : DrinfeldCenter C))) =
        if w ∘ (symbolCorrespondence x).letters = z then 1 else 0 := by
    intro f' g hin hout P
    refine (P.finrank_space_tubes k hdim r (g.symm.trans e₀) ρ
      ((symbolCorrespondence x).letters.trans ρ) (fun j => ?_) (fun j => ?_) z w).trans ?_
    · rw [Homeomorph.trans_apply, ← hin, Homeomorph.symm_apply_apply]
      exact hρ j
    · rw [Homeomorph.trans_apply, ← hout, symbolEquiv_point, Homeomorph.symm_apply_apply,
        Equiv.trans_apply]
      exact hρ _
    · refine if_congr ⟨fun e => funext fun i => ?_, fun e => funext fun i => ?_⟩ rfl rfl
      · simpa using (congrFun e (ρ ((symbolCorrespondence x).letters i))).symm
      · subst e
        simp
  cases x <;> exact key _ (Homeomorph.refl _) (fun _ => rfl) (fun _ => rfl) P

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
