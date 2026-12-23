import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Separation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StateWords

/-!
# States of a connected closed Frobenius object are values of words

The comparison with oriented bordisms carries powers of a connected closed commutative Frobenius
object to powers of the circle, closings with handles to closings with handles. Every state of the
circle being the value of a word, separation by closings and faithfulness give the same for the
object.

## Main results

* `MooreBordism.exists_closingWord_compatible`.
* `MooreBordism.exists_word_eval_eq`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

noncomputable section

namespace Canon.MooreBordism

open FrobeniusWord SymmetricMonoidalBicategoryData

attribute [local instance] TQFT.circleMonObj TQFT.circleComonObj

/-- A bordism between conjugates by cylinders of diffeomorphisms has the surface of the given
one. -/
theorem exists_bordism_conj {X X' Y Y' : Bord 1} {f : X' ⟶ X} {g : Y ⟶ Y'}
    (hf : TQFT.IsDiffeoHom f) (hg : TQFT.IsDiffeoHom g) (W : Bordism X.manifold Y.manifold) :
    ∃ W' : Bordism X'.manifold Y'.manifold, Bord.homMk W' = f ≫ Bord.homMk W ≫ g ∧
      Nonempty (W'.carrier ≃ₜ W.carrier) := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨ψ, hψ, rfl⟩ := hg
  refine ⟨(W.postcomp ψ hψ).precomp φ hφ, ?_, ⟨Homeomorph.refl _⟩⟩
  rw [Bord.homMk_comp_ofDiffeomorph, Bord.ofDiffeomorph_comp_homMk]

variable {A : (unit : BordismPoints ℤˣ) ⟶ unit} [ConnectedSpace (closedManifold A).carrier]
  [MonObj A] [ComonObj A]

omit [MonObj A] [ComonObj A] in
/-- The curve of a connected closed bordism is a circle. -/
theorem exists_isDiffeoHom_circle :
    ∃ a : toObj A ⟶ Bord.circle, TQFT.IsDiffeoHom a := by
  obtain ⟨φ, hφ⟩ := TQFT.exists_diffeomorph_of_componentCount_eq (X := closedManifold A)
    (X' := Bord.circle.manifold) (by
      rw [show TQFT.componentCount Bord.circle.manifold.carrier = 1 from TQFT.componentCount_circle]
      exact (Nat.card_eq_one_iff_unique.2 ⟨Bordism.subsingleton_components,
        ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩⟩))
  exact ⟨_, φ, hφ, rfl⟩

/-- The closed comparison carries closings of the powers of the object to closings of powers of
the circle along diffeomorphisms. -/
theorem exists_closingWord_compatible : ∀ n : ℕ,
    ∃ d : endComparison.obj (tensorPow A n) ⟶ tensorPow Bord.circle n, TQFT.IsDiffeoHom d ∧
      ∀ k : Fin n → ℕ, endComparison.map ((closingWord k).eval A) ≫ idEmptyIso.hom =
        d ≫ (closingWord k).eval Bord.circle
  | 0 => ⟨idEmptyIso.hom, ⟨_, _, rfl⟩, fun k ↦
      (congrArg (· ≫ idEmptyIso.hom) (endComparison.map_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)⟩
  | n + 1 => by
    obtain ⟨d, hd, hc⟩ := exists_closingWord_compatible n
    obtain ⟨a, ha⟩ := exists_isDiffeoHom_circle (A := A)
    have hC : TQFT.IsDiffeoHom (compIso A (tensorPow A n :)).inv := ⟨_, _, rfl⟩
    refine ⟨(compIso A (tensorPow A n :)).inv ≫ (a ⊗ₘ d), hC.comp (ha.tensorHom hd), fun k ↦ ?_⟩
    -- the first factor with its handles is a cap of the circle
    have hcap : endComparison.map (handlesCounit A (k 0)) ≫ idEmptyIso.hom =
        a ≫ handlesCounit Bord.circle (k 0) := by
      obtain ⟨W, hW, hWc, hWχ⟩ := exists_connected_map_handlesCounit (A := A) (k 0)
      have := ha.isIso
      have hI : TQFT.IsDiffeoHom idEmptyIso.hom := ⟨_, _, rfl⟩
      obtain ⟨W', hW', ⟨Φ⟩⟩ := exists_bordism_conj ha.inv hI W
      have : ConnectedSpace W'.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
      rw [← TQFT.eq_handlesCounit_of_connectedSpace (hWχ.of_homeomorph Φ.symm), hW', hW]
      exact ((IsIso.hom_inv_id_assoc a _)).symm
    -- the identification of the first factor beside the empty manifold
    have hunit : (compIso A (MooreBordism.id BordismPoints.empty)).hom ≫
        endComparison.map (ρ_ A).hom ≫ a = (a ⊗ₘ idEmptyIso.hom) ≫ (ρ_ Bord.circle).hom := by
      have hρ : TQFT.IsDiffeoHom (endComparison.map (ρ_ A).hom) := by
        rw [show (ρ_ A).hom = eqToHom (MooreBordism.comp_id A) from rfl, eqToHom_map]
        exact TQFT.IsDiffeoHom.eqToHom _
      have hI : TQFT.IsDiffeoHom idEmptyIso.hom := ⟨_, _, rfl⟩
      refine TQFT.IsDiffeoHom.eq_of_componentCount_le_one
        (TQFT.IsDiffeoHom.comp ⟨_, _, rfl⟩ (hρ.comp ha))
        ((ha.tensorHom hI).comp (TQFT.IsDiffeoHom.rightUnitor_hom _)) ?_
      exact TQFT.componentCount_circle.le
    set c := (closingWord (k ∘ Fin.succ)).eval A
    set c' := (closingWord (k ∘ Fin.succ)).eval Bord.circle
    have hwhisker : endComparison.map (A ◁ c) = (compIso A (tensorPow A n :)).inv ≫
        (𝟙 (toObj A) ⊗ₘ endComparison.map c) ≫
          (compIso A (MooreBordism.id BordismPoints.empty)).hom :=
      ((Iso.inv_comp_eq _).2 (TwoCell.toBord_hcomp_id_left (M := A) c)).symm
    have hC0 : endComparison.map c = d ≫ c' ≫ idEmptyIso.inv :=
      ((Iso.eq_comp_inv idEmptyIso).2 (hc _)).trans (Category.assoc _ _ _)
    have key {Q C0 U : Bord 1} (i₀ : toObj A ⊗ C0 ⟶ U) (r : U ⟶ toObj A)
        (d : Q ⟶ tensorPow Bord.circle n) (c' : tensorPow Bord.circle n ⟶ 𝟙_ (Bord 1))
        (e : C0 ≅ 𝟙_ (Bord 1)) (f : Bord.circle ⟶ 𝟙_ (Bord 1)) {g : toObj A ⟶ C0}
        (hg : g ≫ e.hom = a ≫ f) (h : i₀ ≫ r ≫ a = (a ⊗ₘ e.hom) ≫ (ρ_ Bord.circle).hom)
        {X : Bord 1} (j : X ⟶ toObj A ⊗ Q) :
        ((j ≫ (𝟙 (toObj A) ⊗ₘ (d ≫ c' ≫ e.inv)) ≫ i₀) ≫ r ≫ g) ≫ e.hom =
          (j ≫ (a ⊗ₘ d)) ≫ Bord.circle ◁ c' ≫ (ρ_ Bord.circle).hom ≫ f := by
      simp only [Category.assoc, hg]
      rw [reassoc_of% h]
      simp only [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id]
    refine Eq.trans ?_ ((key
      (compIso A (MooreBordism.id BordismPoints.empty)).hom (endComparison.map (ρ_ A).hom) d c'
      idEmptyIso _ hcap hunit _).trans (congrArg _ (eval_closingWord (A := Bord.circle) k).symm))
    refine congrArg (· ≫ idEmptyIso.hom) ((congrArg endComparison.map (eval_closingWord k)).trans
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) ?_ (Functor.map_comp _ _ _))))
    exact hwhisker.trans (congrArg (fun z ↦ (compIso A (tensorPow A n :)).inv ≫
      (𝟙 (toObj A) ⊗ₘ z) ≫ (compIso A (MooreBordism.id BordismPoints.empty)).hom) hC0)

variable [IsFrobeniusObj A] [IsCommMonObj A]

/-- Every state of a connected closed commutative Frobenius object is the value of a word. -/
theorem exists_word_eval_eq {m : ℕ} (x : tensorPow A 0 ⟶ tensorPow A m) :
    ∃ w : FrobeniusWord 0 m, w.eval A = x := by
  obtain ⟨d, hd, hc⟩ := exists_closingWord_compatible (A := A) m
  have := hd.isIso
  obtain ⟨w, hw⟩ := TQFT.isValue_circle (a := 0) (idEmptyIso.inv ≫ endComparison.map x ≫ d)
  refine ⟨w, TwoCell.toBord_injective ?_⟩
  obtain ⟨w', hw'⟩ := TQFT.isValue_circle (a := 0)
    (idEmptyIso.inv ≫ endComparison.map (w.eval A) ≫ d)
  have e : w'.invariant = w.invariant := invariant_eq_of_closingWord fun k ↦ by
    obtain ⟨V, hV, hS⟩ := TQFT.exists_hasGenera_eval_circle (w'.comp (closingWord k))
    obtain ⟨V', hV', hS'⟩ := TQFT.exists_hasGenera_map_state (A := A) endComparison idEmptyIso
      exists_connected_map_closedAct (w.comp (closingWord k)).invariant
    refine hS.unique hS' (Bord.homMk_eq_iff.1 (hV.trans (Eq.trans ?_ hV'.symm)))
    rw [← eval_eq_state, eval, eval, hw', Functor.map_comp]
    have key {P Q : Bord 1} (i : 𝟙_ (Bord 1) ⟶ P) (s : P ⟶ Q) {R : Bord 1} (d : Q ⟶ R)
        (f : R ⟶ 𝟙_ (Bord 1)) {Z : Bord 1} {g : Q ⟶ Z} {e : Z ⟶ 𝟙_ (Bord 1)}
        (h : g ≫ e = d ≫ f) : (i ≫ s ≫ d) ≫ f = i ≫ (s ≫ g) ≫ e := by
      simp [h]
    exact key _ _ _ _ (hc k)
  have hww : w'.eval Bord.circle = w.eval Bord.circle := by
    have := TQFT.isFrobeniusObj_circle
    have := TQFT.isCommMonObj_circle
    exact eval_eq_of_invariant_eq e
  exact (cancel_mono d).1 ((cancel_epi idEmptyIso.inv).1 (hw'.symm.trans (hww.trans hw)))

end Canon.MooreBordism
