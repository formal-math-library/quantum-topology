import Canon.Lemmas.Supergeometry.Line.CircleSpinors
import Canon.Lemmas.Supergeometry.Line.FermionConstant
import Canon.Lemmas.Supergeometry.Line.FermionDuality
import Canon.Lemmas.Supergeometry.Line.FermionFockModule
import Canon.Lemmas.Supergeometry.Line.FermionUnique
import Canon.Lemmas.Supergeometry.Line.InsertionClosed
import Canon.Supergeometry.EuclideanLine.Twist.FreeFermions

/-!
# Tests of the twists of free fermions

There is a twist of free fermions of every degree `n`, and only one up to isomorphism.  It is the
constant twist if `n = 0`, the tensor product of those of degrees `a` and `b` if `n = a + b` and
these have the same sign, and dual to that of degree `-n`.  The twist of degree minus one is the
fermionic one, whose values over the point are those that the source describes.  It gives an object
the Clifford algebra of the spinors on its core, and a closed bordism the dual of the top exterior
power of its harmonic spinors.
-/

noncomputable section

namespace Supermanifold.FreeFermionsSanity

open LineBordism LineBordism.Over ModuleSheaf
open scoped Manifold

/-- There is a twist of every degree. -/
theorem exists_freeFermions (n : ℤ) :
    ∃ T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}, Nonempty (FreeFermions n T) :=
  Supermanifold.exists_freeFermions n

/-- The constant twist is the twist of degree zero. -/
theorem nonempty_freeFermions_zero :
    Nonempty (FreeFermions 0 (constantTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1})) :=
  ⟨freeFermionsZero⟩

/-- The constant twist is not the twist of another degree. -/
theorem isEmpty_freeFermions (n : ℤ) (hn : n ≠ 0) :
    IsEmpty (FreeFermions n (constantTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1})) :=
  isEmpty_freeFermions_constantTwist hn

/-- At the point zero of the super Euclidean line, with the positive side `t > 0`, the twist of
degree `n ≠ 0` has an odd insertion with the square `∓ 1`. -/
theorem exists_insert_sq (n : ℤ) (hn : n ≠ 0) :
    ∃ (T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}) (F : FreeFermions n T)
      (p : (refl pointObject.overPoint).MovingFrame n.natAbs ⊤),
        F.insert (U := ⊤) (refl pointObject.overPoint) [] ≠ 0 ∧
          (T.obj (refl pointObject.overPoint)).HasDegree (F.insert _ [p]) 1 ∧
          (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ (F.insert _ [p])
            (F.insert _ [p]) = -n.sign • F.insert _ [] := by
  obtain ⟨T, ⟨F⟩⟩ := Supermanifold.exists_freeFermions n
  obtain ⟨p, -⟩ := LineObject.exists_frames isPoint_superDomain pointObject
    (⟨0, Int.natAbs_pos.2 hn⟩ : Fin n.natAbs)
  exact ⟨T, F, p default,
    F.insert_nil_ne_zero _ (s := isPoint_superDomain.2.2.some.default) trivial,
    F.hasDegree_insert _ _, F.glue_insert_self_pointObject _⟩

end Supermanifold.FreeFermionsSanity

namespace Supplements.FreeFermionsSanity

open Supermanifold LineBordism LineBordism.Over LineFamily ModuleSheaf Module Set TopologicalSpace
open scoped Manifold

variable {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} {n : ℤ}
  {T T' T₀ : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T)

section Choice

theorem iso_ext {θ θ' : T.Iso T'} (h : ∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S}
    (B : LineBordism.Over A₀ A₁), θ.hom B = θ'.hom B) : θ = θ' := by
  obtain ⟨f, g, hg, _⟩ := θ
  obtain ⟨f', g', _, hf', _⟩ := θ'
  obtain rfl : @f = @f' := by
    funext S A₀ A₁ B
    exact h B
  obtain rfl : @g = @g' := by
    funext S A₀ A₁ B
    exact Operator.ext (funext fun U => LinearMap.ext fun x =>
      (congrArg _ (hf' B U x).symm).trans (hg B U _))
  rfl

/-- **Uniqueness.**  Two twists of free fermions of the same degree are isomorphic, by exactly one
isomorphism that preserves the insertions. -/
theorem existsUnique_iso (F' : FreeFermions n T') :
    ∃! θ : T.Iso T', ∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S}
      (B : LineBordism.Over A₀ A₁) U (L : List (B.MovingFrame n.natAbs U)),
        (θ.hom B).app U (F.insert B L) = F'.insert B L := by
  refine ⟨F.twistIso F', fun B U L => F.comparison_insert F' B L, fun θ hθ => iso_ext fun B => ?_⟩
  exact (F.existsUnique_operator F' B).unique (fun U L => hθ B U L)
    fun U L => F.comparison_insert F' B L

end Choice

section Insertions

/-- The vacuum of an identity bordism is the unit. -/
theorem insert_nil (A : LineObject.ToPoint S) : F.insert (refl A) [] = T.one A :=
  (F.insert_nil A ⊤).trans (ModuleSheaf.restrict_refl _ _ _)

/-- The parity of an insertion is that of the number of frames. -/
theorem parity_insert (B : LineBordism.Over A₀ A₁) {U : Opens S.space}
    (L : List (B.MovingFrame n.natAbs U)) :
    (T.obj B).parity U (F.insert B L) = (-1 : ℤ) ^ L.length • F.insert B L :=
  F.hasDegree_insert B L

/-- Two insertions anticommute. -/
theorem insert_swap (B : LineBordism.Over A₀ A₁) {U : Opens S.space}
    (p q : B.MovingFrame n.natAbs U) : F.insert B [p, q] = -F.insert B [q, p] :=
  eq_neg_of_add_eq_zero_left (F.insert_pair_add_swap B p q)

/-- **Fock spaces.**  Over the point the value of a bordism is its Fock space: exactly one
isomorphism sends the products of frames to the insertions. -/
theorem existsUnique_fockSpace_equiv (hS : S.IsPoint) (B : LineBordism.Over A₀ A₁)
    (s : (⊤ : Opens S.space)) :
    ∃! e : B.FockSpace n.natAbs s.1 ≃ₗ[ℝ] (T.obj B).sections ⊤,
      ∀ L : List (B.MovingFrame n.natAbs ⊤), e (MovingFrame.product L s) = F.insert B L := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨N, -, ι, _, L, hs, hb⟩ :=
    MovingFrame.exists_basis_near (U := ⊤) (s := s.1) B.toLineBordism n trivial
  obtain rfl : N = ⊤ := top_le_iff.1 fun t _ => Subsingleton.elim s.1 t ▸ hs
  obtain ⟨b, hb'⟩ := hb s
  have hb'' (i) : b.map (B.fockEquiv n s.1) i = MovingFrame.product (L i) s := by
    rw [Basis.map_apply, hb', MovingFrame.fockEquiv_wedge]
  let c : Basis ι ℝ ((T.obj B).sections ⊤) :=
    .ofEquivFun (.symm (.ofBijective _ ((F.isBasis_of_wedge B hb).bijective_real hS)))
  have hc (i) : c i = F.insert B (L i) := by
    classical
    exact (congrFun (Basis.coe_ofEquivFun _) i).trans
      ((Fintype.linearCombination_apply_single ℝ _ i 1).trans (one_smul ℝ _))
  let e := (b.map (B.fockEquiv n s.1)).equiv c (.refl ι)
  have he (i) : e (MovingFrame.product (L i) s) = F.insert B (L i) :=
    (congrArg e (hb'' i).symm).trans ((Basis.equiv_apply _ i _ _).trans (hc i))
  refine ⟨e, fun L' => ?_, fun e' h => LinearEquiv.toLinearMap_injective
    ((b.map (B.fockEquiv n s.1)).ext fun i => ?_)⟩
  · have h : MovingFrame.wedge L' s = ∑ i, b.repr (MovingFrame.wedge L' s) i •
        MovingFrame.wedge (L i) s := by
      conv_lhs => rw [← b.sum_repr (MovingFrame.wedge L' s)]
      simp only [hb']
    rw [F.insert_eq_sum B (c := fun i => b.repr (MovingFrame.wedge L' s) i) (L := L)
      fun t => Subsingleton.elim s t ▸ h, ← MovingFrame.fockEquiv_wedge]
    conv_lhs => rw [h]
    simp only [map_sum, map_smul, MovingFrame.fockEquiv_wedge, he]
  · rw [hb'']
    exact (h (L i)).trans (he i).symm

end Insertions

section Powers

include F in
/-- **Powers.**  The tensor product of the twists of degrees `m` and `n` with the same sign is that
of degree `m + n`. -/
theorem nonempty_product {m : ℤ} (h : 0 ≤ m * n) (F₀ : FreeFermions m T₀)
    (F' : FreeFermions (m + n) T') : Nonempty (T₀.Product T T') :=
  ⟨F₀.product h F F'⟩

include F in
/-- **Duality.**  On a closed bordism the lines of the twists of degrees `n` and `-n` are dual to
each other: their tensor product is the constant line. -/
theorem exists_isTensor (F' : FreeFermions (-n) T') (F₀ : FreeFermions 0 T₀)
    [IsEmpty A₀.1.core.space] [IsEmpty A₁.1.core.space] (B : LineBordism.Over A₀ A₁) :
    ∃ β : Bilinear (T.obj B) (T'.obj B) (T₀.obj B), β.IsTensor :=
  ⟨F.pairing F' F₀ B, F.isTensor_pairing F' F₀ B⟩

include F in
/-- On every bordism they have a pairing with values in the twist of degree zero, with dual bases
near every parameter.  The pairings are natural. -/
theorem exists_pairing (F' : FreeFermions (-n) T') (F₀ : FreeFermions 0 T₀) :
    ∃ β : ∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁),
        Bilinear (T.obj B) (T'.obj B) (T₀.obj B),
      (∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁)
        (s : S.space), ∃ (N : Opens S.space) (ι : Type) (_ : Fintype ι)
          (e : ι → (T.obj B).sections N) (e' : ι → (T'.obj B).sections N),
            s ∈ N ∧ (T.obj B).IsBasis e ∧ (T'.obj B).IsBasis e' ∧ ∀ i,
              (β B).app N (e i) (e' i) = F₀.insert B [] ∧ ∀ j ≠ i, (β B).app N (e i) (e' j) = 0) ∧
      ∀ {S' S : Supermanifold.{0}} {f : Hom S' S} {A₀' A₁' : LineObject.ToPoint S'}
        {A₀ A₁ : LineObject.ToPoint S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
        (φ : Over.Map f B' B) U x y, (T₀.map φ).app U ((β B).app U x y) =
          (β B').app _ ((T.map φ).app U x) ((T'.map φ).app U y) :=
  ⟨F.pairing F' F₀, F.exists_dual_bases F' F₀, F.map_pairing F' F₀⟩

end Powers

section Fermionic

/-- **The fermionic twist.**  The twist of degree `-1` has Clifford algebras, Fock modules and vacua
that make it the fermionic twist. -/
theorem nonempty_fermion (F : FreeFermions (-1) T) : Nonempty (Fermion T) :=
  ⟨flatFermion.congr ((freeFermions (-1)).twistIso F)⟩

/-- **Agreement with the source.**  A twist with the Clifford algebras of spinors, the Fock modules
and the duals of top exterior powers that the source describes has the same values over the point as
the twist of degree `-1`: exactly one family of isomorphisms preserves the spinors, the vacua and
the actions of the algebras. -/
theorem existsUnique_linearEquiv_of_fermion (F : FreeFermions (-1) T) (F' : Fermion T')
    (hS : S.IsPoint) : ∃ G : Fermion T,
      ∃! φ : ∀ (A₀ A₁ : LineObject.ToPoint S) (B : LineBordism.Over A₀ A₁),
          (T'.obj B).sections ⊤ ≃ₗ[ℝ] (T.obj B).sections ⊤,
        (∀ A a, φ A A (refl A) (F'.spinor hS A a) = G.spinor hS A a) ∧
        (∀ A₀ A₁ (B : LineBordism.Over A₀ A₁) k hk d,
          φ A₀ A₁ B (F'.vacuum hS B k hk d) = G.vacuum hS B k hk d) ∧
        ∀ A₀ A₁ (B : LineBordism.Over A₀ A₁),
          (∀ a x, φ A₀ A₁ B ((T'.glue (.reflRight B)).app ⊤ a x) =
            (T.glue (.reflRight B)).app ⊤ (φ A₁ A₁ (refl A₁) a) (φ A₀ A₁ B x)) ∧
          ∀ x a, φ A₀ A₁ B ((T'.glue (.reflLeft B)).app ⊤ x a) =
            (T.glue (.reflLeft B)).app ⊤ (φ A₀ A₁ B x) (φ A₀ A₀ (refl A₀) a) :=
  let ⟨G⟩ := nonempty_fermion F
  ⟨G, F'.existsUnique_linearEquiv G hS⟩

include F in
/-- **Tensor powers.**  The twist of degree `n` is the tensor power with the exponent `|n|` of the
twist whose degree is the sign of `n`. -/
theorem isPower_sign (F₀ : FreeFermions n.sign T₀) : FermionicPowers.IsPower T₀ n.natAbs T :=
  (FermionicPowers.isPower_flatCliffordTwist n.sign n.natAbs
    ((mul_comm _ _).trans (Int.sign_mul_natAbs n)).symm).congr ((freeFermions n.sign).twistIso F₀)
      ((freeFermions n).twistIso F)

/-- **The dual twist.**  The tensor product of the twists of degrees `1` and `-1` is equivalent to
the constant twist. -/
theorem exists_isEquivalence (F : FreeFermions 1 T) (F' : FreeFermions (-1) T') :
    ∃ P, FermionicPowers.IsProduct T T' P ∧
      ∃ Φ : LineFieldTheory P 𝓘(ℝ, PUnit.{1}) PUnit.{1}, FermionicPowers.IsEquivalence Φ := by
  obtain ⟨P, h, h'⟩ := FermionicPowers.exists_isProduct_isEquivalence
  exact ⟨P, h.congr ((freeFermions 1).twistIso F) ((freeFermions (-1)).twistIso F') (.refl P), h'⟩

end Fermionic

section Objects

/-- **Objects.**  The twist of degree `-1` gives an object over the point the Clifford algebra of
the spinors on its core, with the form that gives the boundary term of Green's formula. -/
theorem exists_isCliffordAlgebra (F : FreeFermions (-1) T) (hS : S.IsPoint)
    (A : LineObject.ToPoint S) :
    ∃ j, A.1.IsCliffordAlgebra ((T.glue (.reflRight (refl A))).app ⊤) (T.one A) j := by
  obtain ⟨p, hp⟩ := LineObject.exists_frames hS A.1 (0 : Fin 1)
  obtain ⟨j, hj, -⟩ := F.exists_isCliffordAlgebra hS (m := .reflRight (refl A)) rfl hp
  exact ⟨j, hj⟩

/-- Frames at all points of the core of an object over the point, in all copies, give a basis of the
functionals on the spinors. -/
theorem exists_basis_coeff (hS : S.IsPoint) (Y : LineObject S) (n : ℤ) :
    ∃ p : Fin n.natAbs × Y.core.space → Y.refl.MovingFrame n.natAbs ⊤,
      ∀ s : (⊤ : Opens S.space),
        ∃ b : Basis (Fin n.natAbs × Y.core.space) ℝ (Dual ℝ (Y.refl.fibreSpinors n.natAbs s.1)),
          ∀ i, b i = (p i).coeff s := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  choose c hc hy using fun y => Y.exists_chart (Y.incl y)
  let a (y : Y.core.space) : Y.refl.family.Frame Y.refl.core :=
    (1, ⟨⟨c y, hc y⟩, ⟨⟨Y.incl y, (core_refl Y).superset ⟨y, rfl⟩⟩, hy y⟩⟩)
  let p (i : Fin n.natAbs × Y.core.space) : Y.refl.MovingFrame n.natAbs ⊤ :=
    (i.1, ⟨.const _ (a i.2), fun _ => Subsingleton.elim _ _⟩)
  refine ⟨p, fun s => ?_⟩
  have := Y.finite_core hS
  have : Finite Y.refl.core := .of_surjective (fun y => ⟨Y.incl y, (core_refl Y).superset ⟨y, rfl⟩⟩)
    fun x => ((core_refl Y).subset x.2).imp fun _ => Subtype.ext
  have hb := LineFamily.bijective_mk (b := fun y => ⟨(a y).toSpin, Subsingleton.elim _ s.1⟩)
    ⟨fun y z e => Y.isEmbedding_incl.1.injective ?_, fun x => ?_⟩
  · refine MovingFrame.exists_basis_coeff ((congrArg Function.Bijective (funext ?_)).mpr
      ((Equiv.sigmaEquivProd _ _).symm.bijective.comp ((Function.bijective_id.prodMap hb).comp
        (Equiv.prodSumDistrib (Fin n.natAbs) Y.core.space Y.core.space).symm.bijective)))
    rintro (x | x) <;> rfl
  · exact (congrArg Subtype.val (a y).point_toSpin).symm.trans ((congrArg Subtype.val e).trans
      (congrArg Subtype.val (a z).point_toSpin))
  · exact ((core_refl Y).subset x.2).imp fun y e => Subtype.ext
      ((congrArg Subtype.val (a y).point_toSpin).trans e)

include F in
/-- The twist of degree `n` gives an object with `k` points over the point an algebra of dimension
`2 ^ (|n| k)`, and the empty object one of dimension one. -/
theorem finrank_obj_refl (hS : S.IsPoint) (A : LineObject.ToPoint S) :
    finrank ℝ ((T.obj (refl A)).sections ⊤) = 2 ^ (n.natAbs * Nat.card A.1.core.space) := by
  classical
  have := A.1.finite_core hS
  have := Fintype.ofFinite A.1.core.space
  let : LinearOrder (Fin n.natAbs × A.1.core.space) := linearOrderOfSTO WellOrderingRel
  obtain ⟨p, hp⟩ := exists_basis_coeff hS A.1 n
  let L (t : Finset (Fin n.natAbs × A.1.core.space)) := t.sort.map p
  have h := (F.isBasis_insert (refl A) L fun s => MovingFrame.exists_basis_product (fun _ hf =>
    Subtype.ext (funext fun a => hf a.1 a.2 (mem_frontier_core_iff.2
      (.inr (surjective_outgoing_refl A.1 _))))) (hp s)).bijective_real hS
  rw [← (LinearEquiv.ofBijective _ h).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_finset,
    Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- In degree `± 1` the odd sections over an object with one point are the multiples of an
insertion. -/
theorem exists_eq_smul (hn : n.natAbs = 1) (hS : S.IsPoint) (A : LineObject.ToPoint S)
    [Unique A.1.core.space] :
    ∃ p : (refl A).MovingFrame n.natAbs ⊤, ∀ x : (T.obj (refl A)).sections ⊤,
      (T.obj (refl A)).HasDegree x 1 → ∃ c : ℝ, x = c • F.insert _ [p] := by
  classical
  have : Subsingleton (Fin n.natAbs) := hn ▸ inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨p, hp⟩ := LineObject.exists_frames hS A.1 (⟨0, hn ▸ one_pos⟩ : Fin n.natAbs)
  let : LinearOrder A.1.core.space := linearOrderOfSTO WellOrderingRel
  have h := (F.isBasis_insert_sort hS hp).bijective_real hS
  refine ⟨p default, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := h.surjective x
  have e : ∑ t : Finset A.1.core.space, c t • F.insert (refl A) (t.sort.map p) =
      c ∅ • F.insert _ [] + c {default} • F.insert _ [p default] := by
    refine (Fintype.sum_eq_add ∅ {default} (Finset.singleton_ne_empty _).symm fun t ht => ?_).trans
      ?_
    · exact ((Finset.subset_singleton_iff.1 fun y _ => Finset.mem_singleton.2
        (Subsingleton.elim y default)).elim ht.1 ht.2).elim
    · rw [Finset.sort_empty, Finset.sort_singleton]
      rfl
  rw [Fintype.linearCombination_apply, e] at hx ⊢
  have h₀ : (T.obj (refl A)).parity ⊤ (F.insert _ []) = F.insert _ [] :=
    (F.hasDegree_insert (refl A) []).trans (one_smul _ _)
  have h₁ : (T.obj (refl A)).parity ⊤ (F.insert _ [p default]) = -F.insert _ [p default] :=
    (F.hasDegree_insert (refl A) [p default]).trans (neg_one_smul _ _)
  have : IsAddTorsionFree ((T.obj (refl A)).sections ⊤) := .of_isTorsionFree ℝ _
  rw [HasDegree, map_add, map_smul, map_smul, h₀, h₁, pow_one, neg_one_smul, neg_add, smul_neg,
    add_left_inj] at hx
  exact ⟨c {default}, add_eq_right.2 (self_eq_neg.1 hx)⟩

theorem exists_smul_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {m : V →ₗ[ℝ] V →ₗ[ℝ] V} {e u : V}
    (hu : u ≠ 0) {ε : ℤˣ} (h : m e e = -(ε : ℤ) • u) (r : ℝ) :
    (∃ c : ℝ, m (c • e) (c • e) = r • u) ↔ (ε : ℤ) * r ≤ 0 := by
  have key (c : ℝ) : m (c • e) (c • e) = (-(ε : ℤ) * c ^ 2 : ℝ) • u := by
    rw [map_smul, map_smul, LinearMap.smul_apply, h, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
      smul_smul]
    congr 1
    push_cast
    ring
  have hε : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨fun ⟨c, hr⟩ => ?_, fun hr => ⟨√(-((ε : ℤ) * r)), ?_⟩⟩
  · rw [← smul_left_injective ℝ hu ((key c).symm.trans hr)]
    exact (by linear_combination (-c ^ 2) * hε :
      ((ε : ℤ) : ℝ) * (-(ε : ℤ) * c ^ 2) = -c ^ 2).trans_le (neg_nonpos.2 (sq_nonneg c))
  · rw [key, Real.sq_sqrt (neg_nonneg.2 hr)]
    congr 1
    linear_combination r * hε

/-- **Signs.**  At the point zero of the line, with the positive side `t > 0`, the squares of odd
sections are the numbers `r ≤ 0` for the twist of degree `1`, and the numbers `r ≥ 0` for that of
degree `-1`. -/
theorem exists_sq_iff {ε : ℤˣ} (F : FreeFermions ε T) (r : ℝ) :
    (∃ x, (T.obj (refl pointObject.overPoint)).HasDegree x 1 ∧
      (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ x x =
        r • T.one pointObject.overPoint) ↔ (ε : ℤ) * r ≤ 0 := by
  have : Unique pointObject.overPoint.1.core.space :=
    inferInstanceAs (Unique pointObject.core.space)
  obtain ⟨p, hp⟩ := exists_eq_smul F (Int.natAbs_of_isUnit ε.isUnit) isPoint_superDomain
    pointObject.overPoint
  have e : (ε : ℤ).sign = ε := by
    obtain rfl | rfl := Int.units_eq_one_or ε <;> rfl
  have h := F.glue_insert_self_pointObject p
  rw [insert_nil F, e] at h
  have h₀ : T.one pointObject.overPoint ≠ 0 := fun h₀ => F.insert_nil_ne_zero
    (U := ⊤) _ (s := isPoint_superDomain.2.2.some.default) trivial ((insert_nil F _).trans h₀)
  rw [← exists_smul_iff h₀ h r]
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨c, rfl⟩ := hp x hx
    exact ⟨c, hr⟩
  · rintro ⟨c, hc⟩
    have h' := F.hasDegree_insert (refl pointObject.overPoint) [p]
    exact ⟨_, (map_smul _ c _).trans ((congrArg (c • ·) h').trans (smul_comm c _ _)), hc⟩

end Objects

section Closed

/-- **Closed bordisms.**  The twist of degree `-1` gives a closed bordism over the point the dual of
the top exterior power of its harmonic spinors. -/
theorem nonempty_linearEquiv (F : FreeFermions (-1) T) (hS : S.IsPoint) [IsEmpty A₀.1.core.space]
    [IsEmpty A₁.1.core.space] (B : LineBordism.Over A₀ A₁) : Nonempty
      ((B.closedSpinors [⋀^Fin (finrank ℝ B.closedSpinors)]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] (T.obj B).sections ⊤) :=
  ⟨(F.existsUnique_linearEquiv hS B rfl).choose⟩

include F in
/-- The twist of degree `n` gives it a line, whose degree is `|n|` times the dimension of the
harmonic spinors. -/
theorem finrank_obj_closed (hS : S.IsPoint) [IsEmpty A₀.1.core.space] [IsEmpty A₁.1.core.space]
    (B : LineBordism.Over A₀ A₁) : finrank ℝ ((T.obj B).sections ⊤) = 1 ∧
      ∀ x, (T.obj B).HasDegree (U := ⊤) x (n.natAbs * finrank ℝ B.closedSpinors) := by
  obtain ⟨-, hS, ⟨⟨⟨s⟩, hs⟩⟩⟩ := hS
  have : Subsingleton S.space := ⟨fun x y => (hs x).trans (hs y).symm⟩
  have s' : (⊤ : Opens S.space) := ⟨s, trivial⟩
  have := B.1.finiteDimensional_closedSpinors hS
  obtain ⟨e, -⟩ := exists_coefficients_of_isEmpty (B := B.1) hS n.natAbs s'
  have := Module.Finite.equiv e
  have hk : finrank ℝ (B.fibreSpinors n.natAbs s') = n.natAbs * finrank ℝ B.closedSpinors := by
    rw [← e.finrank_eq, finrank_pi_fintype]
    simp
  obtain ⟨c, p, hc⟩ := exists_basis_fibreSpinors hk
  have hb := (F.isBasis_insert_of_isEmpty B c hc).bijective_smul hS s
  refine ⟨((LinearEquiv.ofBijective _ hb).finrank_eq.symm.trans (finrank_self ℝ)), fun x => ?_⟩
  obtain ⟨r, rfl⟩ := hb.surjective x
  have h := F.hasDegree_insert B (List.ofFn fun i => MovingFrame.const (p i))
  rw [List.length_ofFn] at h
  exact (map_smul _ r _).trans ((congrArg (r • ·) h).trans (smul_comm _ _ _))

include F in
/-- **Circles.**  On a circle the line of the twist of degree `n` is odd if `n` is odd and the spin
structure is the periodic one (`ε = 1`), for which the circle has a harmonic spinor, and even
otherwise. -/
theorem hasDegree_circle {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ) (x) :
    (T.obj ((productCoords (p := 0) 0 ⊤).spinCircleBordism hℓ ε).overPoint).HasDegree (U := ⊤) x
      (if ε = 1 then n.natAbs else 0) := by
  have : IsEmpty (emptyObject (superDomain 0 0 ⊤)).overPoint.1.core.space :=
    inferInstanceAs (IsEmpty (emptyObject (superDomain 0 0 ⊤)).core.space)
  have h := (finrank_obj_closed F isPoint_superDomain
    ((productCoords (p := 0) 0 ⊤).spinCircleBordism hℓ ε).overPoint).2 x
  have h' := finrank_eq_of_rank_eq
    ((productCoords (p := 0) 0 ⊤).rank_closedSpinors_spinCircleBordism rfl hℓ ε)
  exact (congrArg (fun k => HasDegree _ x (n.natAbs * k)) h').mp h |>.trans (by split_ifs <;> simp)

end Closed

end Supplements.FreeFermionsSanity

end
