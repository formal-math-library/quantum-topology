import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Closing
import Canon.Other.Proofs.Lemmas.Manifold.FlatDisc
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ClosedScalars
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CrosscapScalars
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StateWords
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnitShape

/-!
# Caps of the circle and the genera of closed words at it

A closed word at the circle is a surface with the genera of the closed components of its invariant,
and a connected bordism from the circle to the empty manifold is determined by its Euler
characteristic: it is handles, then the disc.

## Main results

* `TQFT.exists_connected_iterate`: a cap behind powers of a handle.
* `TQFT.exists_hasGenera_eval_circle`.
* `TQFT.eq_handlesCounit_of_connectedSpace`.
-/

open CategoryTheory MonoidalCategory Set
open scoped MonObj ComonObj

noncomputable section

namespace Canon.TQFT

open FrobeniusWord

/-- A connected bordism out of a nonempty manifold, followed by a connected one, is connected. -/
theorem connectedSpace_comp {X Y Z : ClosedOrientedManifold 1} (W : Bordism X Y)
    (V : Bordism Y Z) [ConnectedSpace W.carrier] [ConnectedSpace V.carrier] (y : Y.carrier) :
    ConnectedSpace (W.comp V).carrier :=
  connectedSpace_comp_of_meets W V fun w ↦ ⟨y,
    PreconnectedSpace.isPreconnected_univ.subset_connectedComponent (mem_univ w) (mem_univ _)⟩

/-- A connected cap of Euler characteristic `1` behind `k` copies of a connected handle of Euler
characteristic `-2` is connected of Euler characteristic `1 - 2 k`. -/
theorem exists_connected_iterate {X E : Bord 1} (x : X.manifold.carrier) (F : ℕ → (X ⟶ E))
    (H : Bordism X.manifold X.manifold) [ConnectedSpace H.carrier]
    (hH : HasEulerChar H.carrier (-2)) (D : Bordism X.manifold E.manifold)
    [ConnectedSpace D.carrier] (hD : HasEulerChar D.carrier 1) (h₀ : Bord.homMk D = F 0)
    (hs : ∀ k, Bord.homMk H ≫ F k = F (k + 1)) (k : ℕ) :
    ∃ W : Bordism X.manifold E.manifold, Bord.homMk W = F k ∧ ConnectedSpace W.carrier ∧
      HasEulerChar W.carrier (1 - 2 * (k : ℤ)) := by
  induction k with
  | zero => exact ⟨D, h₀, ‹_›, by rwa [show 1 - 2 * ((0 : ℕ) : ℤ) = 1 by simp]⟩
  | succ k ih =>
    obtain ⟨W, hW, _, hχ⟩ := ih
    refine ⟨H.comp W, ?_, connectedSpace_comp H W x, ?_⟩
    · rw [← hs, ← hW]
      exact (Bord.homMk_comp H W).symm
    · rw [show 1 - 2 * ((k + 1 : ℕ) : ℤ) = -2 + (1 - 2 * (k : ℤ)) by push_cast; ring]
      exact hasEulerChar_comp _ _ hH hχ

attribute [local instance] circleMonObj circleComonObj

/-- Handles and the disc form a connected cap. -/
theorem exists_connected_handlesCounit_circle (k : ℕ) :
    ∃ W : Bordism Bord.circle.manifold (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := Bord.circle) (Y := 𝟙_ (Bord 1)) W = handlesCounit Bord.circle k ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (1 - 2 * (k : ℤ)) := by
  have : ConnectedSpace pantsMul.carrier := Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace pantsComul.carrier := Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace (pantsComul.comp pantsMul).carrier :=
    connectedSpace_comp pantsComul pantsMul (.inl (1 : Circle))
  have : ConnectedSpace discTo.carrier := UnknotTube.connectedSpace_collaredDisc
  refine exists_connected_iterate (X := Bord.circle) (E := 𝟙_ (Bord 1)) (1 : Circle)
    (handlesCounit Bord.circle) (pantsComul.comp pantsMul) ?_ discTo hasEulerChar_disc rfl
    (fun k ↦ ?_) k
  · rw [show (-2 : ℤ) = -1 + -1 by norm_num]
    exact hasEulerChar_comp _ _ hasEulerChar_pantsComul hasEulerChar_pantsMul
  · rw [← Bord.homMk_comp, handlesCounit, handle]
    rfl

/-- The closed scalar of each genus at the circle is a connected surface of that genus. -/
theorem exists_connected_closedAct_circle (g : ℕ) :
    ∃ W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W = closedAct Bord.circle g 0 ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (2 - 2 * (g : ℤ)) := by
  obtain ⟨W, hW, _, hχ⟩ := exists_connected_handlesCounit_circle g
  have : ConnectedSpace discFrom.carrier := UnknotTube.connectedSpace_collaredDisc
  refine ⟨discFrom.comp W, ?_, connectedSpace_comp discFrom W (1 : Circle), ?_⟩
  · rw [closedAct_zero, show genusState Bord.circle g ≫ ε[Bord.circle] =
      η[Bord.circle] ≫ handlesCounit Bord.circle g by
      rw [← genusState, genusState_handlesCounit, Nat.zero_add], ← hW]
    exact (Bord.homMk_comp discFrom W).symm
  · rw [show 2 - 2 * (g : ℤ) = 1 + (1 - 2 * (g : ℤ)) by ring]
    exact hasEulerChar_comp _ _ hasEulerChar_disc hχ

/-- A closed word at the circle is a surface with the genera of its invariant. -/
theorem exists_hasGenera_eval_circle (v : FrobeniusWord 0 0) :
    ∃ W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W = v.eval Bord.circle ∧
        W.HasGenera v.invariant.closed := by
  have := isFrobeniusObj_circle
  have := isCommMonObj_circle
  obtain ⟨W, hW, hS⟩ := exists_hasGenera_map_state (A := Bord.circle) (𝟭 (Bord 1)) (Iso.refl _)
    (fun g ↦ by
      obtain ⟨W, hW, h⟩ := exists_connected_closedAct_circle g
      exact ⟨W, hW.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm), h⟩)
    v.invariant
  exact ⟨W, hW.trans (by simp [eval_eq_state]; rfl), hS⟩

/-- A connected bordism from the circle to the empty manifold is handles, then the disc. -/
theorem eq_handlesCounit_of_connectedSpace
    {W : Bordism Bord.circle.manifold (ClosedOrientedManifold.empty 1)} [ConnectedSpace W.carrier]
    {k : ℕ} (hχ : HasEulerChar W.carrier (1 - 2 * (k : ℤ))) :
    Bord.homMk (X := Bord.circle) (Y := 𝟙_ (Bord 1)) W = handlesCounit Bord.circle k := by
  have := isFrobeniusObj_circle
  have := isCommMonObj_circle
  have key : ∀ (V : Bordism Bord.circle.manifold (ClosedOrientedManifold.empty 1)),
      ConnectedSpace V.carrier → HasEulerChar V.carrier (1 - 2 * (k : ℤ)) →
      ∃ w : FrobeniusWord 0 1, w.eval Bord.circle = (η[Bord.circle] ≫ Δ[Bord.circle] ≫
          Bord.circle ◁ Bord.homMk (X := Bord.circle) (Y := 𝟙_ (Bord 1)) V ≫
            (ρ_ Bord.circle).hom) ≫ (ρ_ Bord.circle).inv ∧
        w.invariant.closed = 0 ∧ w.invariant.genus 0 = k := by
    intro V _ hV
    obtain ⟨w, hw⟩ := isValue_circle (a := 0) (b := 1) ((η[Bord.circle] ≫ Δ[Bord.circle] ≫
      Bord.circle ◁ Bord.homMk (X := Bord.circle) (Y := 𝟙_ (Bord 1)) V ≫
        (ρ_ Bord.circle).hom) ≫ (ρ_ Bord.circle).inv)
    refine ⟨w, hw, ?_⟩
    obtain ⟨N, hN, hS⟩ := exists_hasGenera_eval_circle (w.comp (.counit 0))
    have : ConnectedSpace discFrom.carrier := UnknotTube.connectedSpace_collaredDisc
    have := connectedSpace_comp discFrom V (1 : Circle)
    have hNe : Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) N =
        Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) (discFrom.comp V) := by
      have h (s : 𝟙_ (Bord 1) ⟶ Bord.circle) : (s ≫ (ρ_ Bord.circle).inv) ≫
          ε[Bord.circle] ▷ 𝟙_ (Bord 1) ≫ (λ_ (𝟙_ (Bord 1))).hom = s ≫ ε[Bord.circle] := by
        simp [unitors_equal]
      refine hN.trans ?_
      rw [eval, hw]
      refine (h _).trans ?_
      have h' (φ : Bord.circle ⟶ 𝟙_ (Bord 1)) : (η[Bord.circle] ≫ Δ[Bord.circle] ≫
          Bord.circle ◁ φ ≫ (ρ_ Bord.circle).hom) ≫ ε[Bord.circle] = η[Bord.circle] ≫ φ := by
        simp only [Category.assoc, comul_whiskerLeft_counit]
      exact (h' _).trans (Bord.homMk_comp discFrom V)
    have e := hS.unique (Bordism.hasGenera_of_connectedSpace (W := discFrom.comp V) (n := k) (by
      rw [show 2 - 2 * (k : ℤ) = 1 + (1 - 2 * (k : ℤ)) by ring]
      exact hasEulerChar_comp _ _ hasEulerChar_disc hV)) (Bord.homMk_eq_iff.1 hNe)
    rw [invariant, act, ← invariant, act, Invariant.counit,
      if_neg (fun ⟨i, _⟩ ↦ i.elim0)] at e
    have e' : w.invariant.genus 0 ::ₘ w.invariant.closed = k ::ₘ 0 := e
    have h0 : w.invariant.genus 0 = k := by
      have := Multiset.mem_cons_self (w.invariant.genus 0) w.invariant.closed
      rw [e'] at this
      simpa using this
    rw [h0] at e'
    exact ⟨(Multiset.cons_inj_right k).1 e', h0⟩
  obtain ⟨V, hV, hVc, hVχ⟩ := exists_connected_handlesCounit_circle k
  rw [← hV]
  obtain ⟨w, hw, hc, hg⟩ := key W ‹_› hχ
  obtain ⟨w', hw', hc', hg'⟩ := key V hVc hVχ
  have e : w.invariant = w'.invariant := by
    ext1
    · rw [hc, hc']
    · exact Setoid.ext fun x y ↦ by
        simp [Subsingleton.elim x y]
    · funext x
      rw [Subsingleton.elim x 0, hg, hg']
  exact hom_ext_of_bend ((cancel_mono (ρ_ Bord.circle).inv).1
    (hw.symm.trans ((eval_eq_of_invariant_eq e).trans hw')))

end Canon.TQFT
