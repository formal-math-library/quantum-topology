/-
Tests of the isomorphism between chains with trivial coefficients and ordinary chains.
-/
import Canon.Lemmas.TwistedAlexander.Orbits
import Canon.Published3.TwistedHomology.TrivialCoefficients

/-!
# Chains with trivial coefficients, tested

* The value of the isomorphism on the class of a simplex with a coefficient.
* For a path connected space `X` the chains of the universal cover with trivial coefficients are the
  singular chains of `X`.
* For the trivial group the chains with twisted coefficients are the ordinary chains.
* For a representation that is not trivial the statement fails.
-/

noncomputable section

namespace Published3.TrivialTwistedChainsSanity

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

variable {k G : Type u} [CommRing k] [Group G] {L : SimplicialObject (Action (Type u) G)}
  {K : SSet.{u}}

/-- The class of `x ⊗ a` goes to the simplex `p x` with coefficient `a`. -/
theorem trivialTwistedChainsIso_twistedChain (A : Rep.{u} k G) [A.ρ.IsTrivial]
    (p : L ⋙ Action.forget (Type u) G ⟶ K) (hp : ∀ n, Function.Surjective (p.app n))
    (ho : ∀ (n : SimplexCategoryᵒᵖ) (x y : (L.obj n).V),
      p.app n x = p.app n y ↔ ∃ g : G, (L.obj n).ρ g x = y)
    (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    (trivialTwistedChainsIso A p hp ho).hom.f n (twistedChain A L n x a) =
      (K.ιChainComplex (R := ModuleCat.of k A.V) (p.app (op ⦋n⦌) x)).hom a :=
  trivialTwistedChainsHom_f_twistedChain A (fun n g x => ((ho n x _).2 ⟨g, rfl⟩).symm) n x a

/-- **The trivial group.**  For the trivial group and any representation the chains with twisted
coefficients are the ordinary chains of the simplicial set. -/
theorem exists_iso_of_subsingleton [Subsingleton G] (A : Rep.{u} k G)
    (L : SimplicialObject (Action (Type u) G)) :
    ∃ e : twistedChains A L ≅
        SSet.chainComplex (L ⋙ Action.forget (Type u) G) (ModuleCat.of k A.V),
      ∀ n x a, e.hom.f n (twistedChain A L n x a) =
        (SSet.ιChainComplex (X := L ⋙ Action.forget (Type u) G) (R := ModuleCat.of k A.V) x).hom
          a := by
  have hA : A.ρ.IsTrivial := ⟨fun g => by
    rw [Subsingleton.elim g 1, map_one]
    rfl⟩
  have ho (n : SimplexCategoryᵒᵖ) (x y : (L.obj n).V) :
      (𝟙 (L ⋙ Action.forget (Type u) G) : _ ⟶ _).app n x =
        (𝟙 (L ⋙ Action.forget (Type u) G) : _ ⟶ _).app n y ↔ ∃ g : G, (L.obj n).ρ g x = y := by
    refine ⟨fun h => ⟨1, ?_⟩, fun ⟨g, hg⟩ => ?_⟩
    · rw [map_one]
      exact h
    · rw [← hg, Subsingleton.elim g 1, map_one]
      rfl
  exact ⟨trivialTwistedChainsIso A (𝟙 _) (fun _ => Function.surjective_id) ho,
    trivialTwistedChainsIso_twistedChain A (𝟙 _) (fun _ => Function.surjective_id) ho⟩

/-- **Spaces.**  For a path connected space `X` and a module `V` the chains of the universal cover
of `X` with coefficients in `V`, on which the fundamental group acts trivially, are the singular
chains of `X` with coefficients in `V`.  The isomorphism projects the simplices to `X`. -/
theorem exists_iso_singularChains {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)
    (V : Type u) [AddCommGroup V] [Module k V] :
    ∃ e : twistedChains (Rep.trivial k (FundamentalGroup X x₀) V)
        (AlgebraicTopology.liftedSimplicesAction X x₀) ≅
          (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k V),
      ∀ (n : ℕ) (s : AlgebraicTopology.LiftedSimplex X x₀ (op ⦋n⦌)) (v : V),
        e.hom.f n (twistedChain (Rep.trivial k (FundamentalGroup X x₀) V)
          (AlgebraicTopology.liftedSimplicesAction X x₀) n s v) =
          ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of k V) s.simplex).hom
            v := by
  let p : AlgebraicTopology.liftedSimplicesAction X x₀ ⋙ Action.forget (Type u) _ ⟶
      TopCat.toSSet.obj (TopCat.of X) :=
    { app := fun n => ↾(fun s : AlgebraicTopology.LiftedSimplex X x₀ n => s.simplex) }
  have hp (n : SimplexCategoryᵒᵖ) : Function.Surjective (p.app n) :=
    AlgebraicTopology.surjective_liftedSimplex_simplex x₀ n
  have ho (n : SimplexCategoryᵒᵖ) (s t : AlgebraicTopology.LiftedSimplex X x₀ n) :
      p.app n s = p.app n t ↔ ∃ g : FundamentalGroup X x₀, g • s = t :=
    ⟨AlgebraicTopology.exists_smul_eq_of_simplex_eq x₀ s t, fun ⟨_, hg⟩ => hg ▸ rfl⟩
  exact ⟨trivialTwistedChainsIso (Rep.trivial k (FundamentalGroup X x₀) V) p hp ho,
    trivialTwistedChainsIso_twistedChain (Rep.trivial k (FundamentalGroup X x₀) V) p hp ho⟩

/-- **The hypothesis is needed.**  For the integers with the sign action of the group of order two
the chains of the point with twisted coefficients are not isomorphic to its ordinary chains: twice
a chain of degree zero is a boundary already in the first complex. -/
theorem not_nonempty_iso_of_sign :
    ¬ Nonempty (twistedChains (Rep.of (Representation.ofDistribMulAction ℤ ℤˣ ℤ))
        ((Functor.const _).obj (Action.trivial ℤˣ PUnit)) ≅
      SSet.chainComplex ((Functor.const _).obj PUnit) (ModuleCat.of ℤ ℤ)) := by
  rintro ⟨e⟩
  let A : Rep.{0} ℤ ℤˣ := Rep.of (Representation.ofDistribMulAction ℤ ℤˣ ℤ)
  let L : SimplicialObject (Action Type ℤˣ) := (Functor.const _).obj (Action.trivial ℤˣ PUnit)
  let K : SSet.{0} := (Functor.const _).obj PUnit
  have h1 : LinearMap.lsmul ℤ ((twistedChains A L).X 0) 2 = 0 := by
    refine twistedChains_lhom_ext fun x a => ?_
    have h : twistedChain A L 0 x (((-1 : ℤˣ) : ℤ) * a) = twistedChain A L 0 x a :=
      twistedChain_smul (A := A) (L := L) (n := 0) (-1 : ℤˣ) x a
    rw [Units.val_neg, Units.val_one, neg_one_mul, map_neg] at h
    change (2 : ℤ) • twistedChain A L 0 x a = 0
    rw [two_zsmul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  let pt : K.obj (op ⦋0⦌) := PUnit.unit
  let v : (K.chainComplex (ModuleCat.of ℤ ℤ)).X 0 ⟶ ModuleCat.of ℤ ℤ :=
    Limits.Cofan.IsColimit.desc (K.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) 0) fun _ => 𝟙 _
  have hv : K.ιChainComplex pt ≫ v = 𝟙 _ :=
    Limits.Cofan.IsColimit.fac (K.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) 0) _ pt
  have he : K.ιChainComplex pt ≫ e.inv.f 0 ≫ e.hom.f 0 ≫ v = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f_assoc, e.inv_hom_id, HomologicalComplex.id_f,
      Category.id_comp, hv]
  let y : (twistedChains A L).X 0 := (K.ιChainComplex pt ≫ e.inv.f 0).hom (1 : ℤ)
  have h2 : (2 : ℤ) • (e.hom.f 0 ≫ v).hom y = 0 :=
    (map_zsmul (e.hom.f 0 ≫ v).hom 2 y).symm.trans
      ((congrArg _ (LinearMap.congr_fun h1 y)).trans (map_zero _))
  have h3 : (e.hom.f 0 ≫ v).hom y = (1 : ℤ) := ConcreteCategory.congr_hom he (1 : ℤ)
  rw [h3] at h2
  exact absurd h2 (by decide)

end Published3.TrivialTwistedChainsSanity

end
