import Canon.TensorCat.ModularCat
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.ModularCat
import Canon.Lemmas.TensorCat.UnitFactor.Vec
import Canon.Lemmas.TensorCat.VecG.SemionGaussSum
import Canon.Lemmas.TensorCat.VecG.ToricCharacterTwist
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.TensorCat.ModularFactor.Sanity
import Canon.TensorCat.Witnesses.PairCategory

/-!
# Tests for modular categories as data and square roots of their anomalies

* The fields of `TensorCat.ModularCat` give back the conditions of the sources, and a modular
  category with simple unit object is one.
* Super vector spaces fail: a fusion category with a ribbon structure whose double braidings
  are trivial is ribbon equivalent to no modular category as data.
* Finite-dimensional vector spaces are a modular category with one factor, whose anomaly is
  `1`; its square roots of the anomaly are `1` and `-1`, and the two resulting pairs are not
  equivalent when `1 ≠ -1`.
* The equivalence of pairs is an equivalence relation, it refines ribbon equivalence, the
  factor matching a given one is unique, matching factors have the same anomaly, and
  equivalent pairs have the same set of square roots.
* Pairs of finite-dimensional vector spaces are a modular category whose unit object is not
  simple, with two factors of anomaly `1`; a square root is chosen for each factor, and the
  choices `(1, -1)` and `(1, 1)` give inequivalent pairs when `1 ≠ -1`.
* The toric code carries two twists, both modular with anomaly `1`, with Gauss sums `2` and
  `-2`; with the same square root `1` they give inequivalent pairs, and equivalent pairs have
  the same Gauss sums.
* The semion is a modular category with Gauss sums `1 + i` and `1 - i` and anomaly `i`; its
  two square roots of the anomaly give two inequivalent pairs, and every pair on the semion
  has `a_s ^ 2 = i`.
* With a simple unit object over an algebraically closed field the global dimension `p^+ p^-`
  is not zero, and the square roots of the anomaly correspond to those of the global
  dimension by multiplication with `p^-`.
* With a simple unit object over an algebraically closed field the rows of the S-matrix are
  characters of the fusion rules, which is equation (101) of the source read on two loops, and
  the Gauss sums `p^+` and `p^-` satisfy the two equations (102) of the source, read on the
  S-matrix.
* The zero category is a modular category with no factor.
* The chosen duals are harmless: the Gauss sums and the anomaly of a factor, and the condition
  of being modular, are the same for any two choices of duals, and replacing the duals of a
  pair gives an equivalent pair.
-/

namespace TensorCat

namespace ModularCatSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ v₂ u u₁ u₂ u₃

/-! ### Modular categories as data -/

section Bundle

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Property. The underlying category of a modular category is a multifusion category over
`k`, its twist is a ribbon structure, and every factor has the scalars as its only
endomorphisms, preserves finitely many classes of simple objects and has a non-degenerate
S-matrix. -/
theorem modularCat_conditions (C : ModularCat.{w, v, u} k) :
    IsMultifusion k C.carrier ∧ IsRibbon C.twist ∧ ∀ s : UnitFactor C.carrier,
      Function.Bijective (algebraMap k (End (s.subobject : C.carrier))) ∧
        ∃ _ : Finite s.simples, (s.sMatrix k C.twist).Nondegenerate :=
  C.isMultimodular

/-- Property. A modular category with a simple unit object, in the sense of
`TensorCat.IsModular`, is a modular category as data, with the same objects and twist. -/
theorem exists_modularCat_of_isModular {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    ∃ M : ModularCat.{w, v, u} k, M.carrier = C ∧ M = ModularCat.ofIsModular k h :=
  ⟨ModularCat.ofIsModular k h, rfl, rfl⟩

/-- Property. When the unit object of a modular category as data is simple, the category is
modular in the sense of `TensorCat.IsModular`. -/
theorem isModular_of_simple_unit (C : ModularCat.{w, v, u} k) [Simple (𝟙_ C.carrier)] :
    IsModular k C.twist :=
  (isMultimodular_iff_isModular k C.twist).1 C.isMultimodular

/-- Property. In a modular category the factors are determined by their underlying objects:
two factors whose underlying objects are isomorphic are equal.  So one factor is chosen in
each isomorphism class of simple subobjects of the unit object. -/
theorem unitFactor_eq_of_iso (C : ModularCat.{w, v, u} k) (s s' : UnitFactor C.carrier)
    (e : (s.subobject : C.carrier) ≅ (s'.subobject : C.carrier)) : s = s' :=
  C.unitFactor_eq_of_iso e

/-- Property. Over an algebraically closed field every modular category carries a square
root of the anomaly in each factor. -/
theorem exists_anomalyRoot (C : ModularCat.{w, v, u} k) :
    ∃ P : AnomalyRootedModularCat.{w, v, u} k, P.toModularCat = C :=
  AnomalyRootedModularCat.exists_toModularCat_eq C

/-- Property. Two square roots of the anomaly of the same factor differ at most by a sign. -/
theorem root_eq_or_eq_neg (k : Type u) [Field k] [IsAlgClosed k] (P Q : AnomalyRootedModularCat.{u, u, u + 1} k)
    (h : P.toModularCat = Q.toModularCat) (s : UnitFactor P.carrier) :
    ∃ s' : UnitFactor Q.carrier, HEq s s' ∧ (P.root s = Q.root s' ∨ P.root s = -Q.root s') := by
  obtain ⟨C, a, ha⟩ := P
  obtain ⟨D, b, hb⟩ := Q
  obtain rfl : C = D := h
  exact ⟨s, HEq.rfl, sq_eq_sq_iff_eq_or_eq_neg.1 ((ha s).trans (hb s).symm)⟩

/-- Degenerate case. The zero category is a modular category as data, with no factor, hence
with exactly one choice of square roots. -/
theorem exists_modularCat_isEmpty_unitFactor :
    ∃ C : ModularCat.{w, v, u} k, IsEmpty (UnitFactor C.carrier) ∧
      ∀ P Q : AnomalyRootedModularCat.{w, v, u} k, P.toModularCat = C → Q.toModularCat = C →
        P = Q := by
  have he : IsEmpty (UnitFactor ZeroCat.{v, u}) :=
    UnitFactor.isEmpty_of_isZero_unit (ZeroCat.isZero _)
  refine ⟨⟨ZeroCat.{v, u}, Iso.refl _,
    ZeroCat.isMultifusion k, ZeroCat.isRibbon_refl, fun s => he.elim s⟩, he, ?_⟩
  rintro ⟨C, a, ha⟩ ⟨D, b, hb⟩ rfl h
  obtain rfl : D = _ := h
  have hab : a = b := funext fun s => he.elim s
  subst hab
  rfl

/-- Non-example. Super vector spaces are not the braided category with twist of a modular
category as data.  Graded vector spaces of `ℤ/2` with the braiding `(-1)^(a b)` and the twist
`-1` on the odd simple object are a fusion category with a ribbon structure, but the double
braiding with the odd simple object is trivial: no modular category as data is ribbon
equivalent to them. -/
theorem not_isRibbonEquivalent_sVec (C : ModularCat.{w, v, u} k) :
    ¬ IsRibbonEquivalent k (VecG.twist (VecG.sVecCocycle k)) C.twist := fun h =>
  ModularFactorSanity.not_isMultimodular_sVec
    ((ModularFactorSanity.isMultimodular_iff_of_isRibbonEquivalent h).2 C.isMultimodular)

end Bundle

/-! ### The equivalence of pairs -/

section Equivalence

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Property. The equivalence of modular categories with a square root of the anomaly in each
factor is reflexive and symmetric. -/
theorem isEquivalent_refl_symm (P : AnomalyRootedModularCat.{w, v₁, u₁} k)
    (Q : AnomalyRootedModularCat.{w, v₂, u₂} k) :
    P.IsEquivalent P ∧ (P.IsEquivalent Q → Q.IsEquivalent P) :=
  ⟨AnomalyRootedModularCat.IsEquivalent.refl P, fun h => h.symm⟩

/-- Property. The equivalence of modular categories with a square root of the anomaly in each
factor is transitive. -/
theorem isEquivalent_trans (P : AnomalyRootedModularCat.{w, v, u₁} k)
    (Q : AnomalyRootedModularCat.{w, v, u₂} k) (R : AnomalyRootedModularCat.{w, v, u₃} k)
    (h₁ : P.IsEquivalent Q) (h₂ : Q.IsEquivalent R) : P.IsEquivalent R :=
  h₁.trans h₂

/-- Property. Equivalent pairs have ribbon equivalent underlying categories: some braided
tensor functor that is an equivalence carries the one twist to the other. -/
theorem isRibbonEquivalent_of_isEquivalent (P : AnomalyRootedModularCat.{w, v₁, u₁} k)
    (Q : AnomalyRootedModularCat.{w, v₂, u₂} k) (h : P.IsEquivalent Q) :
    IsRibbonEquivalent k P.twist Q.twist :=
  h.isRibbonEquivalent

/-- Property. The matching factor exists and is unique: under a monoidal equivalence `F` of
modular categories every factor `s` of the source has exactly one factor of the target whose
underlying object is isomorphic to `F s`. -/
theorem existsUnique_matching_factor (C : ModularCat.{w, v₁, u₁} k)
    (D : ModularCat.{w, v₂, u₂} k) (F : C.carrier ⥤ D.carrier) [F.Monoidal] [F.IsEquivalence]
    (s : UnitFactor C.carrier) :
    ∃! s' : UnitFactor D.carrier,
      Nonempty (F.obj (s.subobject : C.carrier) ≅ (s'.subobject : D.carrier)) := by
  refine ⟨UnitFactor.map F s, ⟨(UnitFactor.mapIso F s).symm⟩, fun s' ⟨e⟩ => ?_⟩
  exact D.unitFactor_eq_of_iso (e.symm ≪≫ (UnitFactor.mapIso F s).symm)

/-- Property. Under a braided tensor equivalence of modular categories that preserves the
twists, matching factors have equal Gauss sums and hence equal anomalies, so that square
roots of the anomalies can be compared. -/
theorem anomaly_eq_of_matching (C : ModularCat.{w, v₁, u₁} k) (D : ModularCat.{w, v₂, u₂} k)
    (F : C.carrier ⥤ D.carrier) [F.Braided] (hF : IsTensorFunctor k F) [F.IsEquivalence]
    (hθ : PreservesTwist F C.twist D.twist) (s : UnitFactor C.carrier)
    (s' : UnitFactor D.carrier)
    (e : F.obj (s.subobject : C.carrier) ≅ (s'.subobject : D.carrier)) :
    s'.anomaly k D.twist = s.anomaly k C.twist :=
  ModularCat.anomaly_eq_of_iso F hF hθ e

/-- Property. When both unit objects are simple there is one factor on each side, and two
pairs are equivalent exactly when the categories are ribbon equivalent and the two square
roots of the anomaly are equal. -/
theorem isEquivalent_iff_of_simple_unit (P : AnomalyRootedModularCat.{w, v₁, u₁} k)
    (Q : AnomalyRootedModularCat.{w, v₂, u₂} k) [Simple (𝟙_ P.carrier)]
    [Simple (𝟙_ Q.carrier)] (s : UnitFactor P.carrier) (s' : UnitFactor Q.carrier) :
    P.IsEquivalent Q ↔ IsRibbonEquivalent k P.twist Q.twist ∧ P.root s = Q.root s' := by
  rw [AnomalyRootedModularCat.isEquivalent_iff_of_simple_unit, s.eq_unit, s'.eq_unit]

/-- Property. Equivalent pairs have the same set of square roots of anomalies: every `a_s` of
the one is an `a'_{s'}` of the other. -/
theorem range_root_eq_of_isEquivalent (k : Type u) [Field k] [IsAlgClosed k]
    (P Q : AnomalyRootedModularCat.{u, u, u + 1} k) (h : P.IsEquivalent Q) :
    Set.range P.root = Set.range Q.root :=
  h.range_root_eq

/-- Property. Equivalent pairs have the same Gauss sums: an equivalence preserves the twists,
so every Gauss sum `p_s^±` of a factor of the one is a Gauss sum of a factor of the other. -/
theorem range_gaussSum_eq_of_isEquivalent (k : Type u) [Field k] [IsAlgClosed k]
    (P Q : AnomalyRootedModularCat.{u, u, u + 1} k) (h : P.IsEquivalent Q) (ε : ℤˣ) :
    (Set.range fun s : UnitFactor P.carrier => s.gaussSum k P.twist ε) =
      Set.range fun s : UnitFactor Q.carrier => s.gaussSum k Q.twist ε :=
  h.range_gaussSum_eq ε

/-- Property. An equivalence matches the square roots with the factors: equivalent pairs have the
same pairs of a square root and a Gauss sum, each pair taken from one factor. -/
theorem range_root_gaussSum_eq_of_isEquivalent (k : Type u) [Field k] [IsAlgClosed k]
    (P Q : AnomalyRootedModularCat.{u, u, u + 1} k) (h : P.IsEquivalent Q) (ε : ℤˣ) :
    (Set.range fun s : UnitFactor P.carrier => (P.root s, s.gaussSum k P.twist ε)) =
      Set.range fun s : UnitFactor Q.carrier => (Q.root s, s.gaussSum k Q.twist ε) := by
  have key : ∀ P Q : AnomalyRootedModularCat.{u, u, u + 1} k, P.IsEquivalent Q →
      (Set.range fun s : UnitFactor P.carrier => (P.root s, s.gaussSum k P.twist ε)) ⊆
        Set.range fun s : UnitFactor Q.carrier => (Q.root s, s.gaussSum k Q.twist ε) := by
    rintro P Q ⟨F, hB, hF, hE, hθ, hroot⟩ _ ⟨s, rfl⟩
    have := hF.additive
    have := hF.linear
    exact ⟨UnitFactor.map F s, Prod.ext (hroot s _ ⟨(UnitFactor.mapIso F s).symm⟩).symm
      (UnitFactor.gaussSum_map k F hθ s ε)⟩
  exact (key P Q h).antisymm (key Q P h.symm)

end Equivalence

/-! ### Finite-dimensional vector spaces -/

section Vec

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Finite-dimensional vector spaces over `k` with the trivial twist and with the square root
`a` of the anomaly `1` of their factor, for an element `a` of `k` with `a ^ 2 = 1`. -/
noncomputable def vec (a : k) (ha : a ^ 2 = 1) : AnomalyRootedModularCat.{u, u, u + 1} k where
  toModularCat := ModularCat.ofIsModular k (fgModuleCat_isModular_refl k)
  root := fun _ => a
  root_sq := fun s => ha.trans (s.anomaly_fgModuleCat_refl k).symm

/-- Example. Finite-dimensional vector spaces with the trivial twist are a modular category
with one factor, of anomaly `1`, and they are anomaly-free. -/
theorem vec_anomaly (a : k) (ha : a ^ 2 = 1) (s : UnitFactor (vec k a ha).carrier) :
    Nonempty (Unique (UnitFactor (vec k a ha).carrier)) ∧
      s.anomaly k (vec k a ha).twist = 1 ∧ (vec k a ha).root s = a ∧
      IsAnomalyFree k (vec k a ha).twist := by
  have : Simple (𝟙_ (vec k a ha).carrier) := fgModuleCat_simple_field (k := k)
  exact ⟨⟨UnitFactor.uniqueOfSimpleUnit⟩, s.anomaly_fgModuleCat_refl k, rfl,
    fgModuleCat_isAnomalyFree_refl k⟩

/-- Value. The square roots of the anomaly of vector spaces are the square roots of `1`: every
pair whose modular category is that of vector spaces with the trivial twist has `a_s = 1` or
`a_s = -1`. -/
theorem root_vec_eq_one_or (P : AnomalyRootedModularCat.{u, u, u + 1} k)
    (hm : IsMultimodular k (Iso.refl (𝟭 (FGModuleCat.{u} k))))
    (h : P.toModularCat =
      { carrier := FGModuleCat.{u} k, twist := Iso.refl _, isMultimodular := hm })
    (s : UnitFactor P.carrier) : P.root s = 1 ∨ P.root s = -1 := by
  obtain ⟨C, a, ha⟩ := P
  obtain rfl : C = _ := h
  exact sq_eq_one_iff.1
    ((ha s).trans (UnitFactor.anomaly_fgModuleCat_refl k s))

/-- Example and non-example. Vector spaces with the square root `a` and with the square root
`b` of the anomaly are equivalent pairs only for `a = b`: with `1` and with `-1` they are two
inequivalent pairs, when `1 ≠ -1` in `k`, although the modular category is the same. -/
theorem isEquivalent_vec_iff (a b : k) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (vec k a ha).IsEquivalent (vec k b hb) ↔ a = b := by
  have h1 : Simple (𝟙_ (vec k a ha).carrier) := fgModuleCat_simple_field (k := k)
  have h2 : Simple (𝟙_ (vec k b hb).carrier) := fgModuleCat_simple_field (k := k)
  rw [AnomalyRootedModularCat.isEquivalent_iff_of_simple_unit]
  exact ⟨fun h => h.2, fun h => ⟨IsRibbonEquivalent.refl k (vec k a ha).toModularCat.isRibbon, h⟩⟩

end Vec

/-! ### Pairs of finite-dimensional vector spaces -/

section PairVec

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Pairs of finite-dimensional vector spaces over `k`, the direct sum of the category of
vector spaces with itself, with the trivial twist: a modular category whose unit object
`(k, k)` is not simple.  Its two factors `(k, 0)` and `(0, k)` have the anomaly `1`; the
factor of index `j` is given the square root `r j`, for a family `r` of two elements of `k`
of square `1`. -/
noncomputable def pairVec (r : WalkingPair → k) (hr : ∀ j, r j ^ 2 = 1) :
    AnomalyRootedModularCat.{u, u, u + 1} k :=
  haveI := (fgModuleCat_isModular_refl k).1.1
  { carrier := Discrete WalkingPair ⥤ FGModuleCat.{u} k
    twist := Iso.refl _
    isMultimodular := familyTwist_refl (ι := WalkingPair) (C := FGModuleCat.{u} k) ▸
      (isMultimodular_familyTwist_iff k (isMultifusion_pair k (FGModuleCat.{u} k)) _).2
        fun _ => fgModuleCat_isModular_refl k
    root := fun s => r s.pairIndex
    root_sq := fun s => (hr _).trans (s.anomaly_pairFGModuleCat_refl k).symm }

/-- Example. Pairs of finite-dimensional vector spaces are a modular category as data whose
unit object is not simple; it has two factors, one of each index, both of anomaly `1`, and
the factor of index `j` carries the square root `r j`. -/
theorem pairVec_root (r : WalkingPair → k) (hr : ∀ j, r j ^ 2 = 1) :
    ¬ Simple (𝟙_ (pairVec k r hr).carrier) ∧
      Nat.card (UnitFactor (pairVec k r hr).carrier) = 2 ∧
      (∀ s : UnitFactor (pairVec k r hr).carrier,
        s.anomaly k (pairVec k r hr).twist = 1 ∧ (pairVec k r hr).root s = r s.pairIndex) ∧
      Set.range (pairVec k r hr).root = Set.range r := by
  have := (fgModuleCat_isModular_refl k).1.1
  obtain ⟨e, -⟩ := UnitFactor.exists_pairEquiv k (C := FGModuleCat.{u} k)
  refine ⟨pair_not_simple_unit, ?_, fun s => ⟨s.anomaly_pairFGModuleCat_refl k, rfl⟩, ?_⟩
  · change Nat.card (UnitFactor (Discrete WalkingPair ⥤ FGModuleCat.{u} k)) = 2
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    rfl
  · exact (UnitFactor.pairIndex_surjective k (C := FGModuleCat.{u} k)).range_comp r

/-- Example and non-example. The square roots are data of the factors: on pairs of vector
spaces, the family of square roots `(1, -1)` gives a pair equivalent to itself and, when
`1 ≠ -1` in `k`, not equivalent to the pair of the family `(1, 1)`, although the modular
category is the same. -/
theorem not_isEquivalent_pairVec (h : (1 : k) ≠ -1) :
    (pairVec k (fun j => WalkingPair.casesOn j 1 (-1)) (by rintro ⟨⟩ <;> simp)).IsEquivalent
        (pairVec k (fun j => WalkingPair.casesOn j 1 (-1)) (by rintro ⟨⟩ <;> simp)) ∧
      (pairVec k (fun j => WalkingPair.casesOn j 1 (-1)) (by rintro ⟨⟩ <;> simp)).toModularCat =
        (pairVec k (fun _ => 1) (by simp)).toModularCat ∧
      ¬ (pairVec k (fun j => WalkingPair.casesOn j 1 (-1)) (by rintro ⟨⟩ <;> simp)).IsEquivalent
        (pairVec k (fun _ => 1) (by simp)) := by
  refine ⟨AnomalyRootedModularCat.IsEquivalent.refl _, rfl, fun he => ?_⟩
  have h1 := he.range_root_eq
  rw [(pairVec_root k _ _).2.2.2, (pairVec_root k _ _).2.2.2] at h1
  have h2 : (-1 : k) ∈ Set.range fun _ : WalkingPair => (1 : k) := by
    rw [← h1]
    exact ⟨WalkingPair.right, rfl⟩
  obtain ⟨_, h3⟩ := h2
  exact h h3

/-- Example. There is a modular category as data whose unit object is not simple: pairs of
finite-dimensional vector spaces. -/
theorem exists_modularCat_not_simple_unit :
    ∃ C : ModularCat.{u, u, u + 1} k, ¬ Simple (𝟙_ C.carrier) :=
  ⟨(pairVec k (fun _ => 1) (by simp)).toModularCat, (pairVec_root k _ _).1⟩

end PairVec

/-! ### The toric code with two twists -/

section Toric

open groupCohomology

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The toric code over a field `k` with `2 ≠ 0`, graded vector spaces of `ℤ/2 × ℤ/2` with the
braiding `(-1)^(a b')`, with its twist `c(g, g)`, whose scalars on the four simple objects are
`1, 1, 1, -1`, and with the square root `1` of the anomaly `1` of its factor. -/
noncomputable def toric (h2 : (2 : k) ≠ 0) : AnomalyRootedModularCat.{u, u, 1} k :=
  haveI := (VecG.isPremodular_twist (VecG.toricCocycle k)).1
  haveI := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))
  { carrier := VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))
    twist := VecG.twist (VecG.toricCocycle k)
    isMultimodular :=
      ((VecG.isModular_twist_iff _).2 (VecG.toricCocycle_nondegenerate h2)).isMultimodular k
    root := fun _ => 1
    root_sq := fun s => by
      rw [UnitFactor.anomaly, s.gaussSum_eq_gaussSumAux k, s.gaussSum_eq_gaussSumAux k,
        VecG.gaussSumAux_toric, VecG.gaussSumAux_toric, div_self h2, one_pow] }

/-- The toric code over a field `k` with `2 ≠ 0` with a second twist, the twist `c(g, g)`
multiplied by the character `(a, b) ↦ (-1)^(a + b)`, whose scalars on the four simple objects
are `1, -1, -1, -1`, and with the square root `1` of the anomaly `1` of its factor. -/
noncomputable def toricTwisted (h2 : (2 : k) ≠ 0) : AnomalyRootedModularCat.{u, u, 1} k :=
  haveI := (VecG.isPremodular_twist (VecG.toricCocycle k)).1
  haveI := IsFusion.simple_unit k (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))
  { carrier := VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k))
    twist := VecG.twist (VecG.toricCocycle k) ≪≫
      VecG.charAut (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)) (VecG.toricSumCharacter k)
    isMultimodular := (VecG.isModular_toric_trans_charAut h2).isMultimodular k
    root := fun _ => 1
    root_sq := fun s => by
      rw [UnitFactor.anomaly, s.gaussSum_eq_gaussSumAux k, s.gaussSum_eq_gaussSumAux k,
        VecG.gaussSumAux_toric_trans_charAut, VecG.gaussSumAux_toric_trans_charAut,
        div_self (neg_ne_zero.2 h2), one_pow] }

/-- Example and non-example. The equivalence of pairs preserves the twists: the toric code
with its two twists gives two pairs on the same braided category, with the same anomaly `1`
and the same square root `1`, whose Gauss sums are `2` and `-2`; they are not equivalent. -/
theorem not_isEquivalent_toric_toricTwisted (h2 : (2 : k) ≠ 0) :
    (∀ (s : UnitFactor (toric k h2).carrier) (ε : ℤˣ),
      s.gaussSum k (toric k h2).twist ε = 2 ∧ s.anomaly k (toric k h2).twist = 1 ∧
        (toric k h2).root s = 1) ∧
      (∀ (s : UnitFactor (toricTwisted k h2).carrier) (ε : ℤˣ),
        s.gaussSum k (toricTwisted k h2).twist ε = -2 ∧
          s.anomaly k (toricTwisted k h2).twist = 1 ∧ (toricTwisted k h2).root s = 1) ∧
      ¬ (toric k h2).IsEquivalent (toricTwisted k h2) := by
  have := (VecG.isPremodular_twist (VecG.toricCocycle k)).1
  have hu := IsFusion.simple_unit k
    (VecG k (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle k)))
  have hu₁ : Simple (𝟙_ (toric k h2).carrier) := hu
  have hu₂ : Simple (𝟙_ (toricTwisted k h2).carrier) := hu
  have hg : ∀ (s : UnitFactor (toric k h2).carrier) (ε : ℤˣ),
      s.gaussSum k (toric k h2).twist ε = 2 := fun s ε =>
    (s.gaussSum_eq_gaussSumAux k _ ε).trans (VecG.gaussSumAux_toric ε)
  have hg' : ∀ (s : UnitFactor (toricTwisted k h2).carrier) (ε : ℤˣ),
      s.gaussSum k (toricTwisted k h2).twist ε = -2 := fun s ε =>
    (s.gaussSum_eq_gaussSumAux k _ ε).trans (VecG.gaussSumAux_toric_trans_charAut ε)
  refine ⟨fun s ε => ⟨hg s ε, ?_, rfl⟩, fun s ε => ⟨hg' s ε, ?_, rfl⟩, fun he => ?_⟩
  · rw [UnitFactor.anomaly, hg, hg, div_self h2]
  · rw [UnitFactor.anomaly, hg', hg', div_self (neg_ne_zero.2 h2)]
  · have h1 : (2 : k) ∈ Set.range fun s : UnitFactor (toricTwisted k h2).carrier =>
        s.gaussSum k (toricTwisted k h2).twist 1 := by
      rw [← he.range_gaussSum_eq 1]
      exact ⟨UnitFactor.unit _, hg _ _⟩
    obtain ⟨s, hs⟩ := h1
    have h3 : (-2 : k) = 2 := (hg' s 1).symm.trans hs
    have h4 : (2 : k) * 2 = 0 := by linear_combination -h3
    exact h2 (mul_self_eq_zero.1 h4)

end Toric

/-! ### The semion -/

section Semion

open groupCohomology

/-- The semion, graded vector spaces of `ℤ/2` over `ℂ` with the abelian 3-cocycle whose
braiding on the generator is `i`, with its twist `c(g, g)`, whose scalars on the two simple
objects are `1` and `i`, and with a square root `a` of the anomaly `i` of its factor. -/
noncomputable def semion (a : ℂ) (ha : a ^ 2 = Complex.I) : AnomalyRootedModularCat.{0, 0, 1} ℂ :=
  haveI := VecG.isModular_semion.1.1
  haveI := IsFusion.simple_unit ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
  { carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
    twist := VecG.twist VecG.semion
    isMultimodular := VecG.isModular_semion.isMultimodular ℂ
    root := fun _ => a
    root_sq := fun s => by
      rw [UnitFactor.anomaly, s.gaussSum_eq_gaussSumAux ℂ, s.gaussSum_eq_gaussSumAux ℂ,
        VecG.gaussSumAux_semion_div, ha] }

/-- Example. The semion is a modular category with one factor, whose Gauss sums are
`p^+ = 1 + i` and `p^- = 1 - i`; its anomaly is the quotient `p^+ / p^- = i`, not the inverse
quotient `-i`, and it is not anomaly-free. -/
theorem semion_anomaly (a : ℂ) (ha : a ^ 2 = Complex.I) (s : UnitFactor (semion a ha).carrier) :
    s.gaussSum ℂ (semion a ha).twist 1 = 1 + Complex.I ∧
      s.gaussSum ℂ (semion a ha).twist (-1) = 1 - Complex.I ∧
      s.anomaly ℂ (semion a ha).twist = Complex.I ∧ (semion a ha).root s = a ∧
      ¬ IsAnomalyFree ℂ (semion a ha).twist := by
  have := VecG.isModular_semion.1.1
  have hu := IsFusion.simple_unit ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
  have hu' : Simple (𝟙_ (semion a ha).carrier) := hu
  have hg : ∀ (t : UnitFactor (semion a ha).carrier) (ε : ℤˣ),
      t.gaussSum ℂ (semion a ha).twist ε = 1 + Complex.I ^ (ε : ℤ) := fun t ε =>
    (t.gaussSum_eq_gaussSumAux ℂ _ ε).trans (VecG.gaussSumAux_semion ε)
  have h1 : s.gaussSum ℂ (semion a ha).twist 1 = 1 + Complex.I := by
    rw [hg]
    simp
  have h2 : ∀ t : UnitFactor (semion a ha).carrier,
      t.gaussSum ℂ (semion a ha).twist (-1) = 1 - Complex.I := fun t => by
    rw [hg]
    simp [Complex.inv_I, sub_eq_add_neg]
  refine ⟨h1, h2 s, ?_, rfl, fun hf => ?_⟩
  · exact (congrArg₂ (· / ·) (s.gaussSum_eq_gaussSumAux ℂ _ 1)
      (s.gaussSum_eq_gaussSumAux ℂ _ (-1))).trans VecG.gaussSumAux_semion_div
  · have h3 := hf.2 s
    rw [h1, h2 s] at h3
    have h4 := congrArg Complex.im h3
    simp at h4
    norm_num at h4

/-- Example and non-example. The anomaly `i` of the semion has two square roots, `a` and
`-a`, and they give two pairs on the semion that are not equivalent; there is such an `a`. -/
theorem isEquivalent_semion_iff :
    (∃ a : ℂ, a ^ 2 = Complex.I) ∧ ∀ (a b : ℂ) (ha : a ^ 2 = Complex.I) (hb : b ^ 2 = Complex.I),
      ((semion a ha).IsEquivalent (semion b hb) ↔ a = b) ∧
        ¬ (semion a ha).IsEquivalent (semion (-a) (by rw [neg_sq, ha])) := by
  have := VecG.isModular_semion.1.1
  have hu := IsFusion.simple_unit ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
  have key : ∀ (a b : ℂ) (ha : a ^ 2 = Complex.I) (hb : b ^ 2 = Complex.I),
      (semion a ha).IsEquivalent (semion b hb) ↔ a = b := fun a b ha hb => by
    have h1 : Simple (𝟙_ (semion a ha).carrier) := hu
    have h2 : Simple (𝟙_ (semion b hb).carrier) := hu
    rw [AnomalyRootedModularCat.isEquivalent_iff_of_simple_unit]
    exact ⟨fun h => h.2,
      fun h => ⟨IsRibbonEquivalent.refl ℂ (semion a ha).toModularCat.isRibbon, h⟩⟩
  refine ⟨IsAlgClosed.exists_pow_nat_eq Complex.I two_pos, fun a b ha hb => ⟨key a b ha hb, ?_⟩⟩
  rw [key]
  intro h
  have h0 : a = 0 := by linear_combination (1 / 2 : ℂ) * h
  rw [h0] at ha
  have h4 := congrArg Complex.im ha
  simp at h4

/-- Value. The anomaly of the semion is `i`: every pair whose modular category is the semion
has `a_s ^ 2 = i`. -/
theorem root_sq_semion (hm : IsMultimodular ℂ (VecG.twist VecG.semion))
    (P : AnomalyRootedModularCat.{0, 0, 1} ℂ)
    (h : P.toModularCat =
      { carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
        twist := VecG.twist VecG.semion
        isMultimodular := hm })
    (s : UnitFactor P.carrier) : P.root s ^ 2 = Complex.I := by
  obtain ⟨C, a, ha⟩ := P
  obtain rfl : C = _ := h
  have := VecG.isModular_semion.1.1
  have hu := IsFusion.simple_unit ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
  rw [ha s]
  exact (congrArg₂ (· / ·) (UnitFactor.gaussSum_eq_gaussSumAux ℂ _ s 1)
    (UnitFactor.gaussSum_eq_gaussSumAux ℂ _ s (-1))).trans VecG.gaussSumAux_semion_div

end Semion

/-! ### Square roots of the anomaly and of the global dimension -/

section GlobalDimension

/-- Property. In a modular category with simple unit object over an algebraically closed field
the product `p^+ p^-` of the Gauss sums of the factor, the global dimension, is not zero, so
the anomaly is a quotient by a non-zero scalar; and an element `a` is a square root of the
anomaly `p^+ / p^-` exactly when `a p^-` is a square root of `p^+ p^-`: the square roots of
the anomaly correspond to the square roots of the global dimension by multiplication with
`p^-`. -/
theorem sq_eq_anomaly_iff (k : Type u) [Field k] [IsAlgClosed k] (C : ModularCat.{u, u, u + 1} k)
    [Simple (𝟙_ C.carrier)] (s : UnitFactor C.carrier) (a : k) :
    s.gaussSum k C.twist 1 * s.gaussSum k C.twist (-1) ≠ 0 ∧
      (a ^ 2 = s.anomaly k C.twist ↔
        (a * s.gaussSum k C.twist (-1)) ^ 2 =
          s.gaussSum k C.twist 1 * s.gaussSum k C.twist (-1)) := by
  have hmod : IsModular k C.twist := (isMultimodular_iff_isModular k C.twist).1 C.isMultimodular
  have hd := hmod.premodularDim_ne_zero k
  rw [← hmod.gaussSum_mul_gaussSum k, ← s.gaussSum_eq_gaussSum k hmod.1,
    ← s.gaussSum_eq_gaussSum k hmod.1] at hd
  have h0 : s.gaussSum k C.twist (-1) ≠ 0 := right_ne_zero_of_mul hd
  refine ⟨hd, ?_⟩
  rw [UnitFactor.anomaly, eq_div_iff h0, mul_pow]
  constructor
  · intro h
    rw [sq (s.gaussSum k C.twist (-1)), ← mul_assoc, h]
  · intro h
    have h1 : (a ^ 2 * s.gaussSum k C.twist (-1)) * s.gaussSum k C.twist (-1) =
        s.gaussSum k C.twist 1 * s.gaussSum k C.twist (-1) := by
      rw [← h]
      ring
    exact mul_right_cancel₀ h0 h1

end GlobalDimension

/-! ### The equations (101) and (102) of the source -/

section Loops

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- Property. The consequence of equation (101) of the source for two loops. In a modular
category with simple unit object over an algebraically closed field the rows of the S-matrix
are characters of the fusion rules: `S_{xy} S_{xz} = dim(x) ∑_w N_{yz}^w S_{xw}` for classes
`x`, `y`, `z` of simple objects, the sum over the classes `w` of simple objects.  This is what
(101) gives when `x` is encircled by `y` and by `z`. -/
theorem sMatrix_mul_sMatrix_eq_sum (C : ModularCat.{w, v, u} k) [Simple (𝟙_ C.carrier)]
    [Fintype (SimpleClass C.carrier)] (x y z : SimpleClass C.carrier) :
    sMatrix k C.twist x y * sMatrix k C.twist x z =
      ribbonScalarDim k C.twist x.out *
        ∑ w : SimpleClass C.carrier,
          (fusionCoeff k y.out z.out w.out : k) * sMatrix k C.twist x w := by
  have hmod : IsModular k C.twist := (isMultimodular_iff_isModular k C.twist).1 C.isMultimodular
  have := hmod.1.1
  exact sMatrix_mul_sMatrix k C.twist hmod.1.2.1 x y z

/-- Property. The two equations (102) of the source, read on the S-matrix. In a modular
category with simple unit object over an algebraically closed field, with Gauss sums `p^+` and
`p^-`, for every class `y` of simple objects `∑_x θ_x dim(x) S_{xy} = dim(y) θ_y⁻¹ p^+` and
`∑_x θ_x⁻¹ dim(x) S_{xy} = dim(y) θ_y p^-`, the sums over the classes `x` of simple objects.
By (101) the left sides are `dim(y)` times the scalars by which `y` is multiplied when it is
encircled by the loops `x` with the weights `θ_x dim(x)` and `θ_x⁻¹ dim(x)`. -/
theorem sum_twistScalar_mul_sMatrix_eq (C : ModularCat.{w, v, u} k) [Simple (𝟙_ C.carrier)]
    [Fintype (SimpleClass C.carrier)] [DecidableEq (SimpleClass C.carrier)]
    (s : UnitFactor C.carrier) (y : SimpleClass C.carrier) :
    ∑ x : SimpleClass C.carrier, twistScalar k C.twist x.out * ribbonScalarDim k C.twist x.out *
        sMatrix k C.twist x y =
      ribbonScalarDim k C.twist y.out * (twistScalar k C.twist y.out)⁻¹ *
        s.gaussSum k C.twist 1 ∧
    ∑ x : SimpleClass C.carrier, (twistScalar k C.twist x.out)⁻¹ *
        ribbonScalarDim k C.twist x.out * sMatrix k C.twist x y =
      ribbonScalarDim k C.twist y.out * twistScalar k C.twist y.out *
        s.gaussSum k C.twist (-1) := by
  have hmod : IsModular k C.twist := (isMultimodular_iff_isModular k C.twist).1 C.isMultimodular
  rw [s.gaussSum_eq_gaussSum k hmod.1, s.gaussSum_eq_gaussSum k hmod.1]
  exact ⟨hmod.1.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix y,
    hmod.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix y⟩

end Loops

/-! ### The choice of duals -/

section Duals

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C)

omit [IsAlgClosed k] in
/-- Choice of duals. The Gauss sums of a factor do not depend on the chosen duals: two
structures of category with right duals give the same sums, hence the same anomaly. -/
theorem gaussSum_eq_of_rightRigid (s : UnitFactor C) (ε : ℤˣ) :
    @UnitFactor.gaussSum k _ C _ _ _ _ _ r₁ θ s ε =
        @UnitFactor.gaussSum k _ C _ _ _ _ _ r₂ θ s ε ∧
      @UnitFactor.anomaly k _ C _ _ _ _ _ r₁ θ s = @UnitFactor.anomaly k _ C _ _ _ _ _ r₂ θ s := by
  have h : ∀ ε : ℤˣ, @UnitFactor.gaussSum k _ C _ _ _ _ _ r₁ θ s ε =
      @UnitFactor.gaussSum k _ C _ _ _ _ _ r₂ θ s ε := fun ε => by
    unfold UnitFactor.gaussSum ribbonDim
    simp only [ribbonTrace_eq_of_rightRigid r₁ r₂]
  refine ⟨h ε, ?_⟩
  unfold UnitFactor.anomaly
  rw [h 1, h (-1)]

omit [IsAlgClosed k] in
/-- Choice of duals. Being a modular category whose unit object need not be simple does not
depend on the chosen duals: the condition holds for one structure of category with right
duals exactly when it holds for any other. -/
theorem isMultimodular_iff_of_rightRigid :
    @IsMultimodular k _ C _ _ _ _ _ r₁ θ ↔ @IsMultimodular k _ C _ _ _ _ _ r₂ θ := by
  have hS : ∀ s : UnitFactor C, @UnitFactor.sMatrix k _ C _ _ _ _ _ r₁ θ s =
      @UnitFactor.sMatrix k _ C _ _ _ _ _ r₂ θ s := fun s => by
    funext i j
    unfold UnitFactor.sMatrix sPairing
    rw [ribbonTrace_eq_of_rightRigid r₁ r₂]
  unfold IsMultimodular
  rw [isRibbon_iff_of_rightRigid r₁ r₂ θ]
  simp only [hS]

/-- A modular category with a square root of the anomaly in each factor, with its duals
replaced by another choice `r`: the same category, twist and elements `a_s`. -/
def withDuals (P : AnomalyRootedModularCat.{w, v, u} k) (r : RightRigidCategory P.carrier) :
    AnomalyRootedModularCat.{w, v, u} k where
  carrier := P.carrier
  rightRigidCategory := r
  twist := P.twist
  isMultimodular :=
    (isMultimodular_iff_of_rightRigid (k := k) P.rightRigidCategory r P.twist).1
      P.isMultimodular
  root := P.root
  root_sq s :=
    (P.root_sq s).trans
      (gaussSum_eq_of_rightRigid (k := k) P.rightRigidCategory r P.twist s 1).2

/-- Choice of duals. A modular category with a square root of the anomaly in each factor does
not depend on the chosen duals: with the duals replaced by another choice the same elements
are square roots of the anomalies, and the resulting pair is equivalent to the given one. -/
theorem isEquivalent_withDuals (P : AnomalyRootedModularCat.{w, v, u} k)
    (r : RightRigidCategory P.carrier) : P.IsEquivalent (withDuals P r) :=
  AnomalyRootedModularCat.IsEquivalent.refl P

end Duals

end ModularCatSanity

end TensorCat
