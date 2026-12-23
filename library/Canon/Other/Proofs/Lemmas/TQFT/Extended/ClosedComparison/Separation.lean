import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.WhiskerLeft
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleSeparation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ClosedScalars
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CrosscapScalars
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnitShape
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Words at a connected closed Frobenius object of the bordism bicategory

A commutative Frobenius object among the closed oriented Moore bordisms, with composition as
product, whose curve is connected has the disc as unit and counit and pairs of pants as operations,
by its unit laws. So its closed scalar of genus `g` is a connected surface of genus `g` and the
values of words of operations determine their invariants.

## Main results

* `MooreBordism.exists_connected_closedScalar`.
* `MooreBordism.invariant_eq_of_eval_eq`.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff MonObj ComonObj

noncomputable section

namespace Canon.MooreBordism

open FrobeniusWord SymmetricMonoidalBicategoryData

/-- The curve of the identity of the empty object has no points. -/
instance isEmpty_id_empty :
    IsEmpty (closedManifold (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ))).carrier :=
  ⟨fun z ↦ ((MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).toSubmanifold.incl_mem z).2⟩

/-- The isomorphism of the object of the identity with the empty manifold. -/
def idEmptyIso : (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).toObj ≅ 𝟙_ (Bord 1) :=
  Bord.isoOfDiffeomorph (Y := 𝟙_ (Bord 1))
    { toEquiv := @Equiv.equivOfIsEmpty _ (ClosedOrientedManifold.empty 1).carrier isEmpty_id_empty
        inferInstance
      contMDiff_toFun := fun x ↦ isEmpty_id_empty.elim x
      contMDiff_invFun := fun x ↦
        isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x }
    fun x ↦ isEmpty_id_empty.elim x

/-- The comparison, read on the monoidal category of endomorphisms of the unit object. -/
abbrev endComparison : ((unit : BordismPoints ℤˣ) ⟶ unit) ⥤ Bord 1 :=
  closedComparison

variable {A : (unit : BordismPoints ℤˣ) ⟶ unit} [ConnectedSpace (closedManifold A).carrier]
  [MonObj A] [ComonObj A]

omit [ComonObj A] in
/-- The unit and the product are a disc and a pair of pants. -/
theorem exists_shape_of_mul_one :
    (∃ D : Bordism (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).closedManifold
        (closedManifold A),
      Bord.homMk (X := (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).toObj)
          (Y := toObj A) D =
        endComparison.map η[A] ∧ ConnectedSpace D.carrier ∧ HasEulerChar D.carrier 1) ∧
      ∃ V : Bordism ((closedManifold A).disjointUnion (closedManifold A)) (closedManifold A),
        Bord.homMk (X := { manifold := (closedManifold A).disjointUnion (closedManifold A) })
            (Y := toObj A) V = (compIso A A).hom ≫ endComparison.map μ[A] ∧
          ConnectedSpace V.carrier ∧ HasEulerChar V.carrier (-1) := by
  obtain ⟨D, hD⟩ := Bord.homMk_surjective (X := (MooreBordism.id _).toObj) (Y := toObj A)
    (endComparison.map η[A])
  obtain ⟨V, hV⟩ := Bord.homMk_surjective
    (X := { manifold := (closedManifold A).disjointUnion (closedManifold A) }) (Y := toObj A)
    ((compIso A A).hom ≫ endComparison.map μ[A])
  have hw : endComparison.map (A ◁ η[A]) ≫ endComparison.map μ[A] =
      endComparison.map (ρ_ A).hom := by
    rw [← Functor.map_comp, MonObj.mul_one]
  have key : Bord.sumHom (𝟙 (toObj A)) (endComparison.map η[A]) ≫ (compIso A A).hom =
      (compIso A (MooreBordism.id BordismPoints.empty)).hom ≫ endComparison.map (A ◁ η[A]) :=
    TwoCell.toBord_hcomp_id_left (M := A) η[A]
  obtain ⟨⟨hDc, hDχ⟩, hVc, hVχ⟩ := Bordism.shape_of_unit (A := toObj A)
    (E := (MooreBordism.id BordismPoints.empty).toObj) (D := D) (V := V) (by
      refine (((congrArg₂ (fun x y ↦ Bord.sumHom (𝟙 (toObj A)) x ≫ y) hD hV).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ endComparison.map μ[A]) key).trans
          ((Category.assoc _ _ _).trans (congrArg _ hw))))) :).symm ▸
        TQFT.IsDiffeoHom.comp ⟨_, _, rfl⟩ ?_
      rw [show (ρ_ A).hom = eqToHom (MooreBordism.comp_id A) from rfl, eqToHom_map]
      exact TQFT.IsDiffeoHom.eqToHom _)
  exact ⟨⟨D, hD, hDc, hDχ⟩, V, hV, hVc, hVχ⟩

omit [MonObj A] in
/-- The counit and the coproduct are a disc and a pair of pants. -/
theorem exists_shape_of_comul_counit :
    (∃ D : Bordism (closedManifold A)
        (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).closedManifold,
      Bord.homMk (X := toObj A)
          (Y := (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).toObj) D =
        endComparison.map ε[A] ∧ ConnectedSpace D.carrier ∧ HasEulerChar D.carrier 1) ∧
      ∃ V : Bordism (closedManifold A) ((closedManifold A).disjointUnion (closedManifold A)),
        Bord.homMk (X := toObj A)
            (Y := { manifold := (closedManifold A).disjointUnion (closedManifold A) }) V =
            endComparison.map Δ[A] ≫ (compIso A A).inv ∧
          ConnectedSpace V.carrier ∧ HasEulerChar V.carrier (-1) := by
  obtain ⟨D, hD⟩ := Bord.homMk_surjective (X := toObj A) (Y := (MooreBordism.id _).toObj)
    (endComparison.map ε[A])
  obtain ⟨V, hV⟩ := Bord.homMk_surjective (X := toObj A)
    (Y := { manifold := (closedManifold A).disjointUnion (closedManifold A) })
    (endComparison.map Δ[A] ≫ (compIso A A).inv)
  have hw : endComparison.map Δ[A] ≫ endComparison.map (A ◁ ε[A]) =
      endComparison.map (ρ_ A).inv := by
    rw [← Functor.map_comp, ComonObj.comul_counit]
  have key : Bord.sumHom (𝟙 (toObj A)) (endComparison.map ε[A]) ≫
        (compIso A (MooreBordism.id BordismPoints.empty)).hom =
      (compIso A A).hom ≫ endComparison.map (A ◁ ε[A]) :=
    TwoCell.toBord_hcomp_id_left (M := A) ε[A]
  obtain ⟨⟨hDc, hDχ⟩, hVc, hVχ⟩ := Bordism.shape_of_counit (A := toObj A)
    (E := (MooreBordism.id BordismPoints.empty).toObj) (D := D) (V := V) (by
      refine ((congrArg₂ (fun x y ↦ x ≫ Bord.sumHom (𝟙 (toObj A)) y) hV hD).trans
        ((Iso.eq_comp_inv (compIso A (MooreBordism.id BordismPoints.empty))).2
          ((Category.assoc _ _ _).trans ((congrArg _ key).trans ((Category.assoc _ _ _).trans
            ((congrArg _ (Iso.inv_hom_id_assoc _ _)).trans hw))))) :).symm ▸
        TQFT.IsDiffeoHom.comp ?_ ⟨_, _, rfl⟩
      rw [show (ρ_ A).inv = eqToHom (MooreBordism.comp_id A).symm from rfl, eqToHom_map]
      exact TQFT.IsDiffeoHom.eqToHom _)
  exact ⟨⟨D, hD, hDc, hDχ⟩, V, hV, hVc, hVχ⟩

/-- Handles and the counit form a connected cap. -/
theorem exists_connected_map_handlesCounit (k : ℕ) :
    ∃ W : Bordism (closedManifold A)
        (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).closedManifold,
      Bord.homMk (X := toObj A)
          (Y := (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).toObj) W =
          endComparison.map (handlesCounit A k) ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (1 - 2 * (k : ℤ)) := by
  obtain ⟨-, Vμ, hμ, hμc, hμχ⟩ := exists_shape_of_mul_one (A := A)
  obtain ⟨⟨Dε, hε, hεc, hεχ⟩, VΔ, hΔ, hΔc, hΔχ⟩ := exists_shape_of_comul_counit (A := A)
  obtain ⟨a⟩ : Nonempty (closedManifold A).carrier := inferInstance
  have : ConnectedSpace (VΔ.comp Vμ).carrier := TQFT.connectedSpace_comp VΔ Vμ (.inl a)
  refine TQFT.exists_connected_iterate (X := toObj A) a
    (fun k ↦ endComparison.map (handlesCounit A k))
    (VΔ.comp Vμ) ?_ Dε hεχ hε (fun k ↦ ?_) k
  · rw [show (-2 : ℤ) = -1 + -1 by norm_num]
    exact TQFT.hasEulerChar_comp _ _ hΔχ hμχ
  · have hcancel {Q R T : Bord 1} (d : Q ⟶ T) (i : R ≅ T) (m : T ⟶ Q) :
        (d ≫ i.inv) ≫ i.hom ≫ m = d ≫ m := by simp
    have e : Bord.homMk (X := toObj A) (Y := toObj A) (VΔ.comp Vμ) =
        endComparison.map (handle A) :=
      (Bord.homMk_comp VΔ Vμ).symm.trans
        ((congrArg₂ _ hΔ hμ).trans ((hcancel _ _ _).trans (Functor.map_comp _ _ _).symm))
    exact (congrArg (· ≫ endComparison.map (handlesCounit A k)) e).trans
      (Functor.map_comp _ _ _).symm

/-- The closed scalar of genus `g` is a connected surface of genus `g`. -/
theorem exists_connected_closedScalar (g : ℕ) :
    ∃ W : Bordism (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).closedManifold
        (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).closedManifold,
      Bord.homMk (X := (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).toObj)
          (Y := (MooreBordism.id (BordismPoints.empty : BordismPoints ℤˣ)).toObj) W =
          endComparison.map (genusState A g ≫ ε[A]) ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (2 - 2 * (g : ℤ)) := by
  obtain ⟨⟨Dη, hη, hηc, hηχ⟩, -⟩ := exists_shape_of_mul_one (A := A)
  obtain ⟨W, hW, hc, hχ⟩ := exists_connected_map_handlesCounit (A := A) g
  obtain ⟨a⟩ : Nonempty (closedManifold A).carrier := inferInstance
  refine ⟨Dη.comp W, ?_, TQFT.connectedSpace_comp Dη W a, ?_⟩
  · have e : η[A] ≫ handlesCounit A g = genusState A g ≫ ε[A] := by
      rw [← genusState, genusState_handlesCounit, Nat.zero_add]
    exact (Bord.homMk_comp Dη W).symm.trans ((congrArg₂ _ hη hW).trans
      ((Functor.map_comp _ _ _).symm.trans (congrArg endComparison.map e)))
  · rw [show 2 - 2 * (g : ℤ) = 1 + (1 - 2 * (g : ℤ)) by ring]
    exact TQFT.hasEulerChar_comp _ _ hηχ hχ

variable [IsFrobeniusObj A] [IsCommMonObj A]

omit [IsFrobeniusObj A] [IsCommMonObj A] in
/-- The closed scalar, read between copies of the empty manifold, is a connected surface. -/
theorem exists_connected_map_closedAct (g : ℕ) :
    ∃ W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W =
          idEmptyIso.inv ≫ endComparison.map (closedAct A g 0) ≫ idEmptyIso.hom ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (2 - 2 * (g : ℤ)) := by
  obtain ⟨W, hW, hc, hχ⟩ := exists_connected_closedScalar (A := A) g
  obtain ⟨W', hW'⟩ := Bord.homMk_surjective (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1))
    (idEmptyIso.inv ≫ endComparison.map (genusState A g ≫ ε[A]) ≫ idEmptyIso.hom)
  rw [← hW] at hW'
  have he := Bord.homMk_eq_iff.1 (hW'.trans (((congrArg (idEmptyIso.inv ≫ ·)
    (Bord.homMk_comp_ofDiffeomorph W _ _))).trans (Bord.ofDiffeomorph_comp_homMk _ _ _)))
  obtain ⟨Φ, -⟩ := he
  have hcc : ConnectedSpace W'.carrier :=
    have key : ∀ {X : Type} [TopologicalSpace X] [ConnectedSpace X] (_ : W'.carrier ≃ₜ X),
        ConnectedSpace W'.carrier := fun e ↦ e.symm.surjective.connectedSpace e.symm.continuous
    @key _ _ hc Φ.toHomeomorph
  refine ⟨W', ?_, hcc, hχ.of_homeomorph Φ.toHomeomorph.symm⟩
  rw [hW', hW, closedAct_zero]
  rfl

/-- Words at a connected commutative Frobenius object of closed oriented Moore bordisms with equal
values have equal invariants. -/
theorem invariant_eq_of_eval_eq {m : ℕ} {w w' : FrobeniusWord 0 m} (h : w.eval A = w'.eval A) :
    w.invariant = w'.invariant :=
  invariant_eq_of_map_eval_eq endComparison
    (TQFT.closed_eq_of_map_state_eq endComparison idEmptyIso exists_connected_map_closedAct)
    (congrArg _ h)

end Canon.MooreBordism
