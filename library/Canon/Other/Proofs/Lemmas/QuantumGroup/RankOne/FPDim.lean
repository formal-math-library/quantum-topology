import Canon.Other.Proofs.Category.Fusion.FPDim
import Canon.Other.Proofs.Lemmas.Category.Fusion.ClassOfTotal
import Canon.Other.Proofs.Lemmas.Category.Fusion.FPDim
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Fusion

/-!
# Frobenius–Perron dimensions in the quotient of tilting modules of quantum `sl₂`

The dimensions `d j` of the classes of the Weyl modules satisfy `d 0 = 1`,
`d (j + 2) = d 1 * d (j + 1) - d j`, are positive for `j ≤ ℓ - 2` and vanish at `ℓ - 1`; the
dimension of the category is the sum of their squares.

## Main results

* `Canon.LusztigSpecialisation.rankOneQuotient_fpDim_recursion`
* `Canon.LusztigSpecialisation.fpDimCategory_rankOneQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

/-- The Frobenius–Perron dimension of a split sum of two objects is the sum of theirs. -/
theorem fpDim_eq_add_of_total (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsFusionCategory k C] {X A B : C} (i : A ⟶ X) (p : X ⟶ A) (j : B ⟶ X)
    (q : X ⟶ B) (hip : i ≫ p = 𝟙 A) (hjq : j ≫ q = 𝟙 B) (htot : p ≫ i + q ≫ j = 𝟙 X) :
    fpDim k X = fpDim k A + fpDim k B := by
  simp only [fpDim]
  rw [GrothendieckRing.classOf_eq_add_of_total k i p j q hip hjq htot, map_add]

namespace LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ζ : kˣ}

attribute [local instance] rankOneRightRigid rankOnePivotal

variable [IsAdditiveSpherical k (RankOneTilting ζ)]
  [IsNormalMonoCategory (NegligibleQuotient (RankOneTilting ζ))]
  [IsNormalEpiCategory (NegligibleQuotient (RankOneTilting ζ))]
  [HasFiniteProducts (NegligibleQuotient (RankOneTilting ζ))]
  [HasKernels (NegligibleQuotient (RankOneTilting ζ))]
  [HasCokernels (NegligibleQuotient (RankOneTilting ζ))]
  [L : LeftRigidCategory (NegligibleQuotient (RankOneTilting ζ))]

/-- The quotient is abelian. -/
@[instance_reducible]
def rankOneQuotientAbelian : Abelian (NegligibleQuotient (RankOneTilting ζ)) := {}

/-- The quotient is rigid. -/
@[instance_reducible]
def rankOneQuotientRigid : RigidCategory (NegligibleQuotient (RankOneTilting ζ)) := { L with }

attribute [local instance] rankOneQuotientAbelian rankOneQuotientRigid

variable [IsFusionCategory k (NegligibleQuotient (RankOneTilting ζ))]
  {ℓ : ℕ} (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0)

/-- The dimensions of the Weyl modules below `ℓ` in the quotient obey the Chebyshev recursion,
start at one, are positive up to `ℓ - 2` and vanish at `ℓ - 1`. -/
theorem rankOneQuotient_fpDim_recursion (hℓ : 2 ≤ ℓ) (hzero : qNat ζ ℓ = 0) :
    ∃ d : ℕ → ℝ, (∀ a : Fin (ℓ - 1), fpDim k (weylClass hne a) = d a) ∧ d 0 = 1 ∧
      (∀ j, j + 2 ≤ ℓ - 1 → d (j + 2) = d 1 * d (j + 1) - d j) ∧
      (∀ j, j ≤ ℓ - 2 → 0 < d j) ∧ d (ℓ - 1) = 0 := by
  let F := NegligibleQuotient.functor (RankOneTilting ζ)
  let d : ℕ → ℝ := fun j => if h : j < ℓ then fpDim k (F.obj (weylTilting hne j h)) else 0
  have hd : ∀ j (h : j < ℓ), d j = fpDim k (F.obj (weylTilting hne j h)) := fun j h => dif_pos h
  refine ⟨d, fun a => (hd a _).symm, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rw [hd 0 (by omega)]
    let e : weylTilting hne 0 (by omega) ≅ 𝟙_ (RankOneTilting ζ) :=
      ObjectProperty.isoMk _ (rankOneWeylZeroIso ζ)
    exact (fpDim_congr k (F.mapIso e)).trans (fpDim_unit k)
  · rw [hd 1 (by omega), hd (j + 1) (by omega), hd j (by omega), hd (j + 2) (by omega)]
    obtain ⟨i₀, p₀, i₂, p₂, h₀, h₂, htot⟩ :=
      exists_clebschGordan (ζ := ζ) (j := j) fun m hm => hne m (by omega)
    let A : RankOneTilting ζ := weylTilting hne j (by omega)
    let B : RankOneTilting ζ := weylTilting hne (j + 2) (by omega)
    let P : RankOneTilting ζ :=
      weylTilting hne 1 (by omega) ⊗ weylTilting hne (j + 1) (by omega)
    let a₀ : P ⟶ A := ObjectProperty.homMk p₀
    let b₀ : A ⟶ P := ObjectProperty.homMk i₀
    let a₂ : P ⟶ B := ObjectProperty.homMk p₂
    let b₂ : B ⟶ P := ObjectProperty.homMk i₂
    have e₀ : b₀ ≫ a₀ = 𝟙 A := ObjectProperty.hom_ext _ h₀
    have e₂ : b₂ ≫ a₂ = 𝟙 B := ObjectProperty.hom_ext _ h₂
    have et : a₀ ≫ b₀ + a₂ ≫ b₂ = 𝟙 P := ObjectProperty.hom_ext _ htot
    have h := fpDim_eq_add_of_total k (F.map b₀) (F.map a₀) (F.map b₂) (F.map a₂)
      ((F.map_comp _ _).symm.trans (congrArg F.map e₀))
      ((F.map_comp _ _).symm.trans (congrArg F.map e₂))
      (by rw [← F.map_comp, ← F.map_comp, ← F.map_add, et]; rfl)
    have ht : fpDim k (F.obj P) = fpDim k (F.obj (weylTilting hne 1 (by omega))) *
        fpDim k (F.obj (weylTilting hne (j + 1) (by omega))) :=
      fpDim_tensor k (F.obj (weylTilting hne 1 (by omega)))
        (F.obj (weylTilting hne (j + 1) (by omega)))
    linarith
  · have hs : Simple (weylClass hne (⟨j, by omega⟩ : Fin (ℓ - 1))) := by
      refine GrothendieckRing.simple_of_finrank_end_eq_one k ?_
      exact finrank_eq_one _ (id_weylClass_ne_zero hne _)
        fun f => (hom_weylClass_eq_smul hne f).imp fun _ hc => hc.symm
    rw [hd j (by omega)]
    exact lt_of_lt_of_le one_pos (one_le_fpDim_of_simple k (weylClass hne ⟨j, _⟩))
  · rw [hd (ℓ - 1) (by omega)]
    have hz : IsZero (F.obj (weylTilting hne (ℓ - 1) (by omega))) := by
      refine (IsZero.iff_id_eq_zero _).2 (((F.map_id _).symm.trans
        ((NegligibleQuotient.map_eq_map_iff _ 0).2 ?_)).trans (F.map_zero _ _))
      rw [sub_zero, isNegligible_id_weylTilting_iff, show ℓ - 1 + 1 = ℓ by omega, hzero]
    rw [fpDim, GrothendieckRing.classOf_of_isZero k hz, map_zero]

/-- The dimension of the quotient is the sum of the squares of the dimensions of the classes of
the simple Weyl modules. -/
theorem fpDimCategory_rankOneQuotient (hgen : ∀ X, RankOneSplits hne X) :
    fpDimCategory k (NegligibleQuotient (RankOneTilting ζ)) =
      ∑ a : Fin (ℓ - 1), fpDim k (weylClass hne a) ^ 2 := by
  classical
  have hs := isSplittingFamily_weylClass hgen
  let cls : Fin (ℓ - 1) → SimpleClass (NegligibleQuotient (RankOneTilting ζ)) :=
    fun a => @SimpleClass.mk _ _ _ (weylClass hne a) (hs.simple a)
  have hbij : Function.Bijective cls := by
    refine ⟨fun a b h => by_contra fun hab => ?_, fun c => ?_⟩
    · have := hs.simple a
      have := hs.simple b
      exact (hs.isEmpty_iso hab).false (SimpleClass.mk_eq_mk_iff.1 h).some
    · obtain ⟨X, hX, rfl⟩ := c.mk_surjective
      obtain ⟨a, ⟨e⟩⟩ := hs.exists_iso_of_simple X
      have := hs.simple a
      exact ⟨a, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩
  rw [fpDimCategory_eq_finsum,
    finsum_congr fun c : SimpleClass (NegligibleQuotient (RankOneTilting ζ)) => rfl,
    ← finsum_eq_of_bijective cls hbij fun _ => rfl, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hs.simple a
  rw [fpDim_congr k (SimpleClass.rep_mk (weylClass hne a)).some]

end LusztigSpecialisation

end Canon

end
