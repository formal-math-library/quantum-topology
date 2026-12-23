/-
The intertwining functors of Beilinson and Bernstein.
-/
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctor.BoundedAbove
import Canon.Lemmas.ComplementaryLemmas.Localization.HomogeneousSpace
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Adjoint
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Intertwining functors

Let `G` be an affine group and `B` a subgroup, and let `Z` be the orbit of the pair `(B, w B)` in
`G/B × G/B`, with projections `p₁` and `p₂` to `G/B`. The intertwining functor pulls a module over
twisted differential operators back along `p₂`, and takes the direct image along `p₁` in degree
zero. Modules on `G/B` are given by their sections on `G`, as in
`Canon.RepresentationTheory.Lie.Localization.HomogeneousSpace`.

## Main definitions

* `ComplementaryLemmas.RegularFunctions.correspondence`: the functor `p₁_* p₂^*` on equivariant modules.
* `ComplementaryLemmas.RegularFunctions.twistedQuotient`: the largest quotient over given twisted
  differential operators.
* `BeilinsonBernstein.IntertwiningData`: the intertwining functor and its left derived functor.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}

section AlgebraicPart

variable {K V : Type*} [Group K] [AddCommGroup V] [Module k V] (T : RegularFunctions k K)

/-- The orbit map of the vector `x` is a regular map with coefficients in the set `W`. -/
def IsRegularIn (ρ : Representation k K V) (W : Set V) (x : V) : Prop :=
  ∃ (n : ℕ) (f : Fin n → T.Ring) (y : Fin n → V), (∀ i, y i ∈ W) ∧
    ∀ b, ρ b x = ∑ i, T.eval b (f i) • y i

variable {T} {ρ : Representation k K V} {W W' : Set V} {x x' : V}

theorem IsRegularIn.mono (h : T.IsRegularIn ρ W x) (hW : W ⊆ W') : T.IsRegularIn ρ W' x := by
  obtain ⟨n, f, y, hy, h⟩ := h
  exact ⟨n, f, y, fun i ↦ hW (hy i), h⟩

theorem IsRegularIn.zero : T.IsRegularIn ρ W 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

theorem IsRegularIn.add (h : T.IsRegularIn ρ W x) (h' : T.IsRegularIn ρ W x') :
    T.IsRegularIn ρ W (x + x') := by
  obtain ⟨n, f, y, hy, h⟩ := h
  obtain ⟨n', f', y', hy', h'⟩ := h'
  refine ⟨n + n', Fin.append f f', Fin.append y y', fun i ↦ ?_, fun b ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left]; exact hy i
    · rw [Fin.append_right]; exact hy' i
  · rw [map_add, h, h', Fin.sum_univ_add]
    simp

/-- `B` acts algebraically on the submodule `W`. -/
def IsAlgebraicOn {M : ModuleCat.{u} (S.EquivariantOperators B)}
    (W : Submodule (S.EquivariantOperators B) M) : Prop :=
  ∀ x ∈ W, (S.restrict B).IsRegularIn (translation M) W x

/-- The largest submodule on which `B` acts algebraically. -/
def algebraicPart (M : ModuleCat.{u} (S.EquivariantOperators B)) :
    Submodule (S.EquivariantOperators B) M :=
  sSup {W | IsAlgebraicOn W}

theorem isAlgebraicOn_algebraicPart (M : ModuleCat.{u} (S.EquivariantOperators B)) :
    IsAlgebraicOn (algebraicPart M) := by
  intro x hx
  have hx' := hx
  rw [algebraicPart, sSup_eq_iSup'] at hx'
  refine Submodule.iSup_induction (R := S.EquivariantOperators B) (M := M)
    (fun W : {W : Submodule (S.EquivariantOperators B) M | IsAlgebraicOn W} ↦ W.1)
    (motive := fun x ↦ (S.restrict B).IsRegularIn (translation M) (algebraicPart M) x)
    hx' ?_ ?_ ?_
  · exact fun W x hx ↦ (W.2 x hx).mono (le_sSup (a := W.1) W.2)
  · exact .zero
  · exact fun x x' h h' ↦ h.add h'

theorem map_algebraicPart_le {M N : ModuleCat.{u} (S.EquivariantOperators B)} (g : M ⟶ N) :
    algebraicPart M ≤ (algebraicPart N).comap g.hom := by
  rw [← Submodule.map_le_iff_le_comap]
  refine le_sSup ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, f, y, hy, h⟩ := isAlgebraicOn_algebraicPart M x hx
  refine ⟨n, f, fun i ↦ g.hom (y i), fun i ↦ Submodule.mem_map_of_mem (hy i), fun b ↦ ?_⟩
  rw [← map_translation, h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_scalar g _ _

variable (S B) in
/-- The largest submodule on which `B` acts algebraically, as a functor. -/
def algebraicPartFunctor : ModuleCat.{u} (S.EquivariantOperators B) ⥤
    ModuleCat.{u} (S.EquivariantOperators B) where
  obj M := ModuleCat.of _ (algebraicPart M)
  map g := ModuleCat.ofHom (g.hom.restrict (map_algebraicPart_le g))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (algebraicPartFunctor S B).Additive where
  map_add := rfl

theorem isAlgebraicOn_top_algebraicPart (M : ModuleCat.{u} (S.EquivariantOperators B)) :
    IsAlgebraicOn (M := (algebraicPartFunctor S B).obj M) ⊤ := by
  rintro ⟨x, hx⟩ -
  obtain ⟨n, f, y, hy, h⟩ := isAlgebraicOn_algebraicPart M x hx
  let j : (algebraicPartFunctor S B).obj M ⟶ M := ModuleCat.ofHom (algebraicPart M).subtype
  refine ⟨n, f, fun i ↦ ⟨y i, hy i⟩, fun _ ↦ trivial, fun b ↦ Subtype.ext ?_⟩
  refine (map_translation j b ⟨x, hx⟩).trans ((h b).trans ?_)
  refine Eq.trans ?_ (map_sum j.hom _ _).symm
  exact Finset.sum_congr rfl fun i _ ↦ (map_scalar j _ ⟨y i, hy i⟩).symm

end AlgebraicPart

section TwistedQuotient

variable (χ : Module.Dual k (PointDerivation k (S.restrict B).Ring))

/-- The submodule generated by the differences between the derivative of the action of `B` and the
derivative that the twist `χ` prescribes. -/
def twistedRelations (M : ModuleCat.{u} (S.EquivariantOperators B)) :
    Submodule (S.EquivariantOperators B) M :=
  Submodule.span (S.EquivariantOperators B) {z | ∃ (x : M) (n : ℕ)
    (f : Fin n → (S.restrict B).Ring) (y : Fin n → M) (η : PointDerivation k (S.restrict B).Ring),
    (∀ b, translation M b x = ∑ i, (S.restrict B).eval b (f i) • y i) ∧
      z = ∑ i, PointDerivation.toForm k _ η (f i) • y i -
        (operator M (S.rightField B η) x + χ η • x)}

theorem map_twistedRelations_le {M N : ModuleCat.{u} (S.EquivariantOperators B)} (g : M ⟶ N) :
    twistedRelations χ M ≤ (twistedRelations χ N).comap g.hom := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, n, f, y, η, h, rfl⟩
  refine Submodule.subset_span ⟨g.hom x, n, f, fun i ↦ g.hom (y i), η, fun b ↦ ?_, ?_⟩
  · rw [← map_translation, h, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_scalar g _ _
  · rw [map_sub, map_sum, map_add, map_operator, map_scalar]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ map_scalar g _ _)

/-- The largest quotient of a module with an algebraic action of `B` that is a module over the
twisted differential operators on `G/B` that belong to `χ`. -/
def twistedQuotient :
    ModuleCat.{u} (S.EquivariantOperators B) ⥤ ModuleCat.{u} (S.EquivariantOperators B) where
  obj M := ModuleCat.of _ (M ⧸ twistedRelations χ M)
  map g := ModuleCat.ofHom (Submodule.mapQ _ _ g.hom (map_twistedRelations_le χ g))
  map_id _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)
  map_comp _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

instance : (twistedQuotient χ).Additive where
  map_add := ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

theorem isTwisted_twistedQuotient (M : ModuleCat.{u} (S.EquivariantOperators B))
    (hM : IsAlgebraicOn (M := M) ⊤) : S.isTwisted B χ ((twistedQuotient χ).obj M) := by
  refine isAlgebraic_iff_forall_exists_sum.2 fun x ↦ ?_
  obtain ⟨x, rfl⟩ := (twistedRelations χ M).mkQ_surjective x
  obtain ⟨n, f, y, -, h⟩ := hM x trivial
  let q : M ⟶ (twistedQuotient χ).obj M := ModuleCat.ofHom (twistedRelations χ M).mkQ
  refine ⟨n, f, fun i ↦ q.hom (y i), fun b ↦ ?_, fun η ↦ ?_⟩
  · refine (map_translation q b x).symm.trans ?_
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_scalar q _ _
  · have hz : q.hom (∑ i, PointDerivation.toForm k _ η (f i) • y i -
        (operator M (S.rightField B η) x + χ η • x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, n, f, y, η, h, rfl⟩)
    rw [map_sub, map_sum, map_add, map_operator, map_scalar, sub_eq_zero] at hz
    refine Eq.trans ?_ (hz.symm.trans (Finset.sum_congr rfl fun i _ ↦ map_scalar q _ _))
    rfl

end TwistedQuotient

variable (S B) (w : G)

/-- The stabilizer `B ∩ w B w⁻¹` of the pair of points `(B, w B)` of `G/B`. -/
def pairStabilizer : Subgroup G := B ⊓ B.comap (MulAut.conj w⁻¹).toMonoidHom

/-- The conjugation by `w⁻¹` from the stabilizer of `(B, w B)` to `B`. -/
def conjugation : pairStabilizer B w →* B where
  toFun b := ⟨w⁻¹ * b * w, by simpa using b.2.2⟩
  map_one' := by simp
  map_mul' b b' := Subtype.ext (by simp [mul_assoc])

/-- The first projection of the orbit of `(B, w B)` on the equivariant operators. -/
def firstProjection : S.EquivariantOperators (pairStabilizer B w) →+* S.EquivariantOperators B :=
  SkewMonoidAlgebra.mapDomainRingHom (f := Subgroup.inclusion inf_le_left) fun _ _ ↦ rfl

/-- The second projection of the orbit of `(B, w B)` on the equivariant operators. It is the right
translation by `w` on `G`, so that it conjugates with `w⁻¹`. -/
def secondProjection : S.EquivariantOperators (pairStabilizer B w) →+* S.EquivariantOperators B :=
  SkewMonoidAlgebra.liftNCRingHom
    ((S.ofOperator B).comp (MulSemiringAction.toRingHom G S.Operators w⁻¹))
    ((S.ofGroup B).comp (conjugation B w)) fun {P b} ↦ by
      refine Eq.trans ?_ (ofGroup_mul_ofOperator _ _).symm
      refine congrArg (fun Q ↦ S.ofOperator B Q * _) ?_
      change w⁻¹ • (b : G) • P = (w⁻¹ * b * w) • w⁻¹ • P
      rw [smul_smul, smul_smul, mul_inv_cancel_right]

/-- The pull-back of modules along the second projection of the orbit of `(B, w B)`, followed by the
direct image of functions along the first projection. -/
def correspondence : ModuleCat.{u} (S.EquivariantOperators B) ⥤
    ModuleCat.{u} (S.EquivariantOperators B) :=
  ModuleCat.restrictScalars (S.secondProjection B w) ⋙
    ModuleCat.coextendScalars (S.firstProjection B w) ⋙ algebraicPartFunctor S B

instance : (S.correspondence B w).Additive :=
  have := (ModuleCat.restrictCoextendScalarsAdj.{u} (S.firstProjection B w)).right_adjoint_additive
  inferInstanceAs (ModuleCat.restrictScalars (S.secondProjection B w) ⋙
    ModuleCat.coextendScalars (S.firstProjection B w) ⋙ algebraicPartFunctor S B).Additive

end ComplementaryLemmas.RegularFunctions

open ComplementaryLemmas ComplementaryLemmas.RegularFunctions CochainComplex.Minus

namespace BeilinsonBernstein

variable {k G : Type u} [Field k] [Group G]

/-- The category `M_qc(D_λ)` of quasi-coherent modules over the sheaf `D_λ` of twisted differential
operators on the flag variety `G/B`. It is `D_{X,χ}` for `χ = λ + ρ`.
See more: milicic-localization-book, Ch. 2, §1, p. 20.
Catalogue: rt-con-derived-intertwining-functor. -/
abbrev TwistedModules (S : RegularFunctions k G) (B : Subgroup G)
    (l : Module.Dual k (PointDerivation k (S.restrict B).Ring)) :=
  (S.isTwisted B (l + S.rho B)).FullSubcategory

/-- What an intertwining functor `I_w` from `M_qc(D_λ)` to `M_qc(D_{wλ})` is made from: an element
`w` and the linear forms `λ` and `wλ`.

In the source `G` is the group of inner automorphisms of a complex semisimple Lie algebra, `B` is a
Borel subgroup, and `w` is an element of the Weyl group. Here `G` and `B` are arbitrary.
See more: milicic-localization-book, §3, unnumbered (p. 49, prose after Lemma 3.4).
Catalogue: rt-con-derived-intertwining-functor. -/
structure IntertwiningData (S : RegularFunctions k G) (B : Subgroup G) where
  /-- An element of `G` that represents `w`. -/
  w : G
  /-- The form `λ` on the Lie algebra of `B`. -/
  source : Module.Dual k (PointDerivation k (S.restrict B).Ring)
  /-- The form `wλ` on the Lie algebra of `B`. -/
  target : Module.Dual k (PointDerivation k (S.restrict B).Ring)
  /-- If `η` and `Ad(w) η` are in the Lie algebra of `B`, then `(wλ)(Ad(w) η) = λ(η)`. -/
  target_adjoint : ∀ η η', S.adjoint w (subgroupDifferential S B η) = subgroupDifferential S B η' →
    target η' = source η

namespace IntertwiningData

variable {S : RegularFunctions k G} {B : Subgroup G} (T : IntertwiningData S B)

/-- The intertwining functor `I_w` from `M_qc(D_λ)` to `M_qc(D_{wλ})`: the largest quotient of
`p₁_* p₂^* V` that is a module over `D_{wλ}`, for the projections `p₁` and `p₂` to `G/B` of the
orbit `Z` of `(B, w B)`.

The source has the direct image `R⁰p₁₊(T ⊗ p₂⁺ V)` of modules over differential operators, where `T`
is the inverse of the line bundle of relative top forms of `p₁`. It is the quotient of the direct
image of the top forms with values in `T ⊗ p₂⁺ V` by the action of the vector fields along the
fibres. As `T` cancels the top forms, this is the quotient of `p₁_* p₂^* V` that is taken here.
See more: milicic-localization-book, §3, unnumbered (p. 49, prose before Lemma 3.4).
Catalogue: rt-con-derived-intertwining-functor. -/
def I : TwistedModules S B T.source ⥤ TwistedModules S B T.target :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ S.correspondence B T.w ⋙
    twistedQuotient (T.target + S.rho B)) fun _ ↦
      isTwisted_twistedQuotient _ _ (isAlgebraicOn_top_algebraicPart _)

instance additive : T.I.Additive where
  map_add := ObjectProperty.hom_ext _ ((ObjectProperty.ι _ ⋙ S.correspondence B T.w ⋙
    twistedQuotient (T.target + S.rho B)).map_add)

/-- The left derived functor `LI_w` of the intertwining functor, on bounded-above complexes. That
`M_qc(D_λ)` has enough projective objects is Lemma 3.4 of the source, and a hypothesis here.
See more: milicic-localization-book, §3, unnumbered (p. 49, prose after Lemma 3.4).
Catalogue: rt-con-derived-intertwining-functor. -/
def leftDerived [EnoughProjectives (TwistedModules S B T.source)] :
    (quasiIso (TwistedModules S B T.source)).Localization ⥤
      (quasiIso (TwistedModules S B T.target)).Localization :=
  (T.I.mapMinus ⋙ (quasiIso _).Q).totalLeftDerived (quasiIso _).Q (quasiIso _)

end IntertwiningData

end BeilinsonBernstein
