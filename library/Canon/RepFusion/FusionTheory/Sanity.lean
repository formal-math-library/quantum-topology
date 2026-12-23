import Canon.RepFusion.FusionTheory
import Canon.Lemmas.RepFusion.SignRep
import Canon.Lemmas.RepFusion.TrivialGroup
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the fusion theory `Rep(G)`

`RepFusion.fusionTheory rep h` is the triple of the fusion spaces, the F-moves and the braiding of
`Rep(G)`, for a labelling `rep` of the irreducible representations.

* The components: the fusion space is `Hom(c, a ⊗ b)`; the F-move carries a left tree
  `φ ⊗ ψ` to right trees of value `φ ≫ (ψ ⊗ id) ≫ α`, it is the only linear map that does so, and
  its inverse does the same with `α⁻¹`; the braiding is the flip `x ⊗ y ↦ y ⊗ x` on vectors and
  is an involution.
* The labels: every finite group has a labelling by a finite set; the label set of a labelling
  is finite; two labellings differ by a bijection of the labels and isomorphisms of the
  representatives, and then have isomorphic fusion spaces; exactly one label is the vacuum, and
  fusion with it is trivial.
* Dimensions: the fusion spaces are the multiplicity spaces of `a ⊗ b`; the squares of the
  dimensions of the representatives add up to `|G|`; a nontrivial group has more than one label,
  a group of order two has exactly two, with the fusion rules of a group.
* The group with two elements: the trivial and the sign representation are a labelling; the
  fusion rules are the addition of `ℤ/2`; the 6j-symbol at four sign labels is `1`, and the
  braiding of two sign labels is `1`, not `-1` as for super vector spaces.
* The trivial group: one label, and never two; the 6j-symbol is `1` and the braiding fixes the
  basis vector.
-/

noncomputable section

universe u

namespace RepFusionTheorySanity

open CategoryTheory MonoidalCategory TensorProduct DirectSum RepFusion

section General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Finite G]
  {M : Type*} [DecidableEq M] (rep : M → FDRep k G) (h : fusionTheory.IsLabelling rep)

/-! ### The three components -/

/-- The first component: the fusion space of `a b c` is the space of the intertwiners from the
representative of `c` to the tensor product of those of `a` and `b`. -/
theorem fusionTheory_fst (a b c : M) :
    ((fusionTheory rep h).1 a b c : Type u) = (rep c ⟶ rep a ⊗ rep b) :=
  rfl

/-- The second component is the family of F-moves. -/
theorem fusionTheory_snd_fst : (fusionTheory rep h).2.1 = fusionTheory.fMove rep h :=
  rfl

/-- The third component is the family of braiding moves. -/
theorem fusionTheory_snd_snd : (fusionTheory rep h).2.2 = fusionTheory.rMove rep :=
  rfl

/-! ### The F-move -/

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- The value of a left tree: `φ ⊗ ψ` in the summand of `e` goes to `φ ≫ (ψ ⊗ id)`. -/
theorem leftTree_lof_tmul (a b c d e : M) (φ : rep d ⟶ rep e ⊗ rep c) (ψ : rep e ⟶ rep a ⊗ rep b) :
    fusionTheory.leftTree rep a b c d (DirectSum.lof k M
      (fun e => fusionTheory.space rep e c d ⊗[k] fusionTheory.space rep a b e) e (φ ⊗ₜ[k] ψ)) =
        φ ≫ (ψ ▷ rep c) :=
  treeMap_lof_tmul (tensorRight (rep c)) rep (rep a ⊗ rep b) (rep d) e φ ψ

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- The value of a right tree: `χ ⊗ ω` in the summand of `f` goes to `χ ≫ (id ⊗ ω)`. -/
theorem rightTree_lof_tmul (a b c d f : M) (χ : rep d ⟶ rep a ⊗ rep f) (ω : rep f ⟶ rep b ⊗ rep c) :
    fusionTheory.rightTree rep a b c d (DirectSum.lof k M
      (fun f => fusionTheory.space rep a f d ⊗[k] fusionTheory.space rep b c f) f (χ ⊗ₜ[k] ω)) =
        χ ≫ (rep a ◁ ω) :=
  treeMap_lof_tmul (tensorLeft (rep a)) rep (rep b ⊗ rep c) (rep d) f χ ω

/-- The F-move preserves the value of a tree, up to the associativity isomorphism. -/
theorem rightTree_fMove (a b c d : M)
    (x : ⨁ e, fusionTheory.space rep e c d ⊗[k] fusionTheory.space rep a b e) :
    fusionTheory.rightTree rep a b c d (fusionTheory.fMove rep h a b c d x) =
      fusionTheory.leftTree rep a b c d x ≫ (α_ (rep a) (rep b) (rep c)).hom :=
  (LinearEquiv.ofBijective (fusionTheory.rightTree rep a b c d)
    (fusionTheory.bijective_rightTree rep h a b c d)).apply_symm_apply _

/-- The defining property of the 6j-symbols: the F-move carries the left tree `φ ⊗ ψ` to right
trees whose value is `φ ≫ (ψ ⊗ id) ≫ α`. -/
theorem rightTree_fMove_lof_tmul (a b c d e : M) (φ : rep d ⟶ rep e ⊗ rep c)
    (ψ : rep e ⟶ rep a ⊗ rep b) :
    fusionTheory.rightTree rep a b c d (fusionTheory.fMove rep h a b c d (DirectSum.lof k M
      (fun e => fusionTheory.space rep e c d ⊗[k] fusionTheory.space rep a b e) e (φ ⊗ₜ[k] ψ))) =
        φ ≫ (ψ ▷ rep c) ≫ (α_ (rep a) (rep b) (rep c)).hom := by
  rw [rightTree_fMove, leftTree_lof_tmul, Category.assoc]

/-- The 6j-symbols are determined by this property: a linear map that carries every left tree
`φ ⊗ ψ` to right trees of value `φ ≫ (ψ ⊗ id) ≫ α` is the F-move. -/
theorem eq_fMove (a b c d : M)
    (F : (⨁ e, fusionTheory.space rep e c d ⊗[k] fusionTheory.space rep a b e) →ₗ[k]
      ⨁ f, fusionTheory.space rep a f d ⊗[k] fusionTheory.space rep b c f)
    (hF : ∀ (e : M) (φ : rep d ⟶ rep e ⊗ rep c) (ψ : rep e ⟶ rep a ⊗ rep b),
      fusionTheory.rightTree rep a b c d (F (DirectSum.lof k M
        (fun e => fusionTheory.space rep e c d ⊗[k] fusionTheory.space rep a b e) e (φ ⊗ₜ[k] ψ))) =
          φ ≫ (ψ ▷ rep c) ≫ (α_ (rep a) (rep b) (rep c)).hom) :
    F = (fusionTheory.fMove rep h a b c d).toLinearMap := by
  refine DirectSum.linearMap_ext k fun e => TensorProduct.ext' fun φ ψ => ?_
  apply (fusionTheory.bijective_rightTree rep h a b c d).1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hF, rightTree_fMove_lof_tmul]

include h in
/-- Every intertwiner from `d` to `a ⊗ (b ⊗ c)` is the value of a vector of right trees. -/
theorem exists_rightTree_eq (a b c d : M) (g : rep d ⟶ rep a ⊗ (rep b ⊗ rep c)) :
    ∃ x, fusionTheory.rightTree rep a b c d x = g :=
  (fusionTheory.bijective_rightTree rep h a b c d).2 g

/-- The inverse of the F-move carries the right tree `χ ⊗ ω` to left trees whose value is
`χ ≫ (id ⊗ ω) ≫ α⁻¹`. -/
theorem leftTree_fMove_symm_lof_tmul (a b c d f : M) (χ : rep d ⟶ rep a ⊗ rep f)
    (ω : rep f ⟶ rep b ⊗ rep c) :
    fusionTheory.leftTree rep a b c d ((fusionTheory.fMove rep h a b c d).symm (DirectSum.lof k M
      (fun f => fusionTheory.space rep a f d ⊗[k] fusionTheory.space rep b c f) f (χ ⊗ₜ[k] ω))) =
        χ ≫ (rep a ◁ ω) ≫ (α_ (rep a) (rep b) (rep c)).inv := by
  have key := rightTree_fMove rep h a b c d ((fusionTheory.fMove rep h a b c d).symm
    (DirectSum.lof k M
      (fun f => fusionTheory.space rep a f d ⊗[k] fusionTheory.space rep b c f) f (χ ⊗ₜ[k] ω)))
  rw [LinearEquiv.apply_symm_apply, rightTree_lof_tmul] at key
  rw [← Category.assoc, key, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-! ### The braiding -/

omit [IsAlgClosed k] [CharZero k] [Finite G] [DecidableEq M] in
/-- The braiding move composes with the symmetry of the category of representations. -/
theorem rMove_apply (a b c : M) (ψ : rep c ⟶ rep a ⊗ rep b) :
    fusionTheory.rMove rep a b c ψ = ψ ≫ (β_ (rep a) (rep b)).hom :=
  rfl

omit [IsAlgClosed k] [CharZero k] [Finite G] [DecidableEq M] in
/-- The braiding is trivial: on vectors it is the flip `x ⊗ y ↦ y ⊗ x` of the two factors. -/
theorem rMove_hom_apply (a b c : M) (ψ : rep c ⟶ rep a ⊗ rep b) (v : rep c) :
    (fusionTheory.rMove rep a b c ψ).hom.hom.hom v =
      TensorProduct.comm k (rep a) (rep b) (ψ.hom.hom.hom v) :=
  rfl

omit [IsAlgClosed k] [CharZero k] [Finite G] [DecidableEq M] in
/-- The braiding is symmetric: exchanging twice is the identity. -/
theorem rMove_rMove (a b c : M) (ψ : rep c ⟶ rep a ⊗ rep b) :
    fusionTheory.rMove rep b a c (fusionTheory.rMove rep a b c ψ) = ψ := by
  rw [rMove_apply, rMove_apply, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

end General

/-! ### The labels -/

section Labels

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Finite G]
  {M : Type*} (rep : M → FDRep k G) (h : fusionTheory.IsLabelling rep)

include h in
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- Distinct labels have non-isomorphic representatives. -/
theorem eq_of_iso (a b : M) (e : rep a ≅ rep b) : a = b := by
  obtain ⟨c, -, huniq⟩ := h.2 (rep b) (h.1 b)
  exact (huniq a ⟨e.symm⟩).trans (huniq b ⟨Iso.refl _⟩).symm

include h in
omit [IsAlgClosed k] in
/-- The label set is finite: a finite group has finitely many irreducible representations up to
isomorphism. -/
theorem finite_of_isLabelling : Finite M := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, S, hS⟩ := exists_simple_representatives (K := k) (H := G)
  choose i hi using fun a => hS (rep a) (h.1 a)
  refine Finite.of_injective i fun a b hab => ?_
  exact eq_of_iso rep h a b ((hi a).some ≪≫ eqToIso (congrArg S hab) ≪≫ (hi b).some.symm)

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- A labelling can be carried along a bijection of label sets. -/
theorem isLabelling_comp_equiv {N : Type*} (e : N ≃ M) (h : fusionTheory.IsLabelling rep) :
    fusionTheory.IsLabelling (rep ∘ e) := by
  refine ⟨fun a => h.1 (e a), fun X hX => ?_⟩
  obtain ⟨a, ha, huniq⟩ := h.2 X hX
  refine ⟨e.symm a, by simpa using ha, fun b hb => ?_⟩
  rw [← huniq (e b) hb, e.symm_apply_apply]

/-- Every finite group has a labelling, by a finite set: the fusion theory `Rep(G)` exists for
every finite group. -/
theorem exists_isLabelling (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (G : Type u)
    [Group G] [Finite G] : ∃ (n : ℕ) (rep : Fin n → FDRep k G), fusionTheory.IsLabelling rep := by
  classical
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n, S, hS⟩ := exists_simple_representatives (K := k) (H := G)
  let P : Fin n → Prop := fun i => Simple (S i) ∧ ∀ j, j < i → ¬ Nonempty (S j ≅ S i)
  have key : fusionTheory.IsLabelling (fun i : {i // P i} => S i.1) := by
    refine ⟨fun i => i.2.1, fun X hX => ?_⟩
    obtain ⟨i₀, hi₀, hmin⟩ := wellFounded_lt.has_min {i | Nonempty (X ≅ S i)} (hS X hX)
    obtain ⟨e₀⟩ := hi₀
    have hP : P i₀ := ⟨Simple.of_iso e₀.symm, fun j hj ⟨e⟩ => hmin j ⟨e₀ ≪≫ e.symm⟩ hj⟩
    refine ⟨⟨i₀, hP⟩, ⟨e₀⟩, fun a ⟨ea⟩ => Subtype.ext ?_⟩
    rcases lt_trichotomy a.1 i₀ with hlt | heq | hgt
    · exact absurd hlt (hmin a.1 ⟨ea⟩)
    · exact heq
    · exact absurd ⟨e₀.symm ≪≫ ea⟩ (a.2.2 i₀ hgt)
  exact ⟨_, _, isLabelling_comp_equiv _ (Fintype.equivFin {i // P i}).symm key⟩

include h in
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- The choice of the labels and of the representatives does not matter: two labellings differ by
a bijection of the label sets under which the representatives are isomorphic. -/
theorem exists_equiv_of_isLabelling {M' : Type*} (rep' : M' → FDRep k G)
    (h' : fusionTheory.IsLabelling rep') :
    ∃ σ : M ≃ M', ∀ a, Nonempty (rep a ≅ rep' (σ a)) := by
  choose f hf using fun a => (h'.2 (rep a) (h.1 a)).exists
  choose g hg using fun a' => (h.2 (rep' a') (h'.1 a')).exists
  refine ⟨⟨f, g, fun a => ?_, fun a' => ?_⟩, hf⟩
  · exact eq_of_iso rep h _ _ ((hg (f a)).some.symm ≪≫ (hf a).some.symm)
  · exact eq_of_iso rep' h' _ _ ((hf (g a')).some.symm ≪≫ (hg a').some.symm)

/-- Isomorphic representatives give isomorphic fusion spaces. -/
theorem nonempty_linearEquiv_fusionTheory [DecidableEq M] {M' : Type*} [DecidableEq M']
    (rep' : M' → FDRep k G) (h' : fusionTheory.IsLabelling rep') (a b c : M) (a' b' c' : M')
    (ea : rep a ≅ rep' a') (eb : rep b ≅ rep' b') (ec : rep c ≅ rep' c') :
    Nonempty ((fusionTheory rep h).1 a b c ≃ₗ[k] (fusionTheory rep' h').1 a' b' c') :=
  ⟨Linear.homCongr k ec (ea ⊗ᵢ eb)⟩

include h in
/-- The vacuum: exactly one label is represented by the trivial representation. -/
theorem existsUnique_iso_tensorUnit : ∃! u, Nonempty (𝟙_ (FDRep k G) ≅ rep u) :=
  h.2 _ simple_tensorUnit

/-- Fusion with the vacuum `u` is trivial: the fusion space `V_c^{ub}` is a line when `b = c` and
zero otherwise. -/
theorem finrank_fusionTheory_unit [DecidableEq M] (u : M) (eu : 𝟙_ (FDRep k G) ≅ rep u)
    (b c : M) : Module.finrank k ((fusionTheory rep h).1 u b c) = if b = c then 1 else 0 := by
  have := h.1 b
  have := h.1 c
  have e : (rep c ⟶ rep u ⊗ rep b) ≃ₗ[k] (rep c ⟶ rep b) :=
    fusionTheory.composeIso (rep c) ((eu.symm ⊗ᵢ Iso.refl (rep b)) ≪≫ λ_ (rep b))
  refine e.finrank_eq.trans ((FDRep.finrank_hom_simple_simple (rep c) (rep b)).trans ?_)
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos ⟨Iso.refl _⟩, if_pos rfl]
  · rw [if_neg fun ⟨e'⟩ => hbc (eq_of_iso rep h c b e').symm, if_neg hbc]

include h in
/-- Over the trivial group there is exactly one label. -/
theorem natCard_of_subsingleton [Subsingleton G] : Nat.card M = 1 := by
  have hsub : Subsingleton M := ⟨fun a b => by
    have := h.1 a
    have := h.1 b
    exact eq_of_iso rep h a b ((nonempty_iso_tensorUnit_of_simple (rep a)).some ≪≫
      (nonempty_iso_tensorUnit_of_simple (rep b)).some.symm)⟩
  have hne : Nonempty M := ⟨(existsUnique_iso_tensorUnit rep h).exists.choose⟩
  exact Nat.card_unique

/-- Over the trivial group two labels are too many: no family indexed by `Bool` is a labelling. -/
theorem not_isLabelling_bool [Subsingleton G] (rep : Bool → FDRep k G) :
    ¬ fusionTheory.IsLabelling rep := fun h => by
  have := natCard_of_subsingleton rep h
  simp at this

end Labels

/-! ### Dimensions -/

section Dimensions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Finite G]
  {M : Type*} [Fintype M] [DecidableEq M] (rep : M → FDRep k G) (h : fusionTheory.IsLabelling rep)

attribute [local instance] finite_underlyingModule

/-- A linear map out of the ground field is its value at `1`. -/
def homUnitEquiv {k : Type u} [Field k] (N : ModuleCat.{u} k) : (ModuleCat.of k k ⟶ N) ≃ₗ[k] N where
  toFun f := f.hom (1 : k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ModuleCat.ofHom (LinearMap.toSpanSingleton k N x)
  left_inv f := by
    ext
    simp
  right_inv x := by simp

include h in
/-- The labels count every representation: the dimension of `Y` is the sum over the labels `c`
of the dimension of the representative of `c` times the number of independent intertwiners from
it to `Y`. -/
theorem finrank_eq_sum_of_isLabelling (Y : FDRep k G) :
    Module.finrank k Y = ∑ c, Module.finrank k (rep c) * Module.finrank k (rep c ⟶ Y) := by
  have hbij := bijective_treeMap (k := k) (underlyingModule (K := k) (H := G)) rep Y
    (ModuleCat.of k k) (hom_eq_zero_of_ne rep h.1 h.2) (exists_eq_smul_id rep h.1)
    (exists_sum_comp_eq_id rep h.2 Y)
  have e := LinearEquiv.ofBijective _ hbij
  have hk : ∀ V : FDRep k G, Module.finrank k (ModuleCat.of k k ⟶ underlyingModule.obj V) =
      Module.finrank k V := fun V => (homUnitEquiv (underlyingModule.obj V)).finrank_eq
  have : ∀ i, Module.Finite k (ModuleCat.of k k ⟶ underlyingModule.obj (rep i)) := fun i =>
    Module.Finite.equiv (homUnitEquiv (underlyingModule.obj (rep i))).symm
  rw [← hk Y, ← e.finrank_eq, Module.finrank_directSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Module.finrank_tensorProduct, hk]

/-- The fusion spaces are the multiplicity spaces of the tensor product: the dimensions of the
`V_c^{ab}`, weighted by the dimensions of the representatives of `c`, add up to the dimension of
`a ⊗ b`. -/
theorem sum_finrank_fusionTheory (a b : M) :
    ∑ c, Module.finrank k (rep c) * Module.finrank k ((fusionTheory rep h).1 a b c) =
      Module.finrank k (rep a) * Module.finrank k (rep b) := by
  rw [← Module.finrank_tensorProduct (R := k) (S := k) (M := rep a) (M' := rep b)]
  exact (finrank_eq_sum_of_isLabelling rep h (rep a ⊗ rep b)).symm

omit [IsAlgClosed k] [Fintype M] [DecidableEq M] in
/-- There are as many independent intertwiners from `V` to `W` as from `W` to `V`. -/
theorem finrank_hom_comm (V W : FDRep k G) :
    Module.finrank k (V ⟶ W) = Module.finrank k (W ⟶ V) := by
  have : Fintype G := Fintype.ofFinite G
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h1 := FDRep.scalar_product_char_eq_finrank_equivariant V W
  have h2 := FDRep.scalar_product_char_eq_finrank_equivariant W V
  have h3 : ∑ g : G, W.character g * V.character g⁻¹ =
      ∑ g : G, V.character g * W.character g⁻¹ := by
    rw [← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [mul_comm]
  rw [h3, h2] at h1
  exact_mod_cast h1.symm

omit [IsAlgClosed k] [CharZero k] [Fintype M] [DecidableEq M] in
/-- The intertwiners from the regular representation to `V` are the vectors of `V`. -/
theorem finrank_regularRep_hom (V : FDRep k G) :
    Module.finrank k (regularRep k G ⟶ V) = Module.finrank k V :=
  ((FDRep.forget₂HomLinearEquiv (regularRep k G) V).symm.trans
    (Rep.leftRegularHomEquiv ((forget₂ (FDRep k G) (Rep k G)).obj V))).finrank_eq

omit [IsAlgClosed k] [CharZero k] [Fintype M] [DecidableEq M] in
/-- The regular representation has dimension `|G|`. -/
theorem finrank_regularRep : Module.finrank k (regularRep k G) = Nat.card G := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact (MonoidAlgebra.coeffLinearEquiv k).finrank_eq.trans
    (Module.finrank_finsupp_self (R := k) (ι := G))

include h in
/-- The squares of the dimensions of the representatives add up to the order of the group: the
labels are all the irreducible representations, each counted once. -/
theorem sum_sq_finrank_of_isLabelling : ∑ c, Module.finrank k (rep c) ^ 2 = Nat.card G := by
  rw [← finrank_regularRep (k := k), finrank_eq_sum_of_isLabelling rep h (regularRep k G)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [finrank_hom_comm, finrank_regularRep_hom, sq]

include h in
omit [Fintype M] [DecidableEq M] [IsAlgClosed k] [CharZero k] [Finite G] in
/-- Every representative has positive dimension. -/
theorem finrank_pos_of_isLabelling (c : M) : 0 < Module.finrank k (rep c) := by
  have := h.1 c
  exact finrank_pos_of_not_isZero (rep c) (Simple.not_isZero (rep c))

omit [IsAlgClosed k] [CharZero k] [Finite G] [Fintype M] [DecidableEq M] in
/-- The representative of the vacuum is one-dimensional. -/
theorem finrank_of_iso_tensorUnit (u : M) (eu : 𝟙_ (FDRep k G) ≅ rep u) :
    Module.finrank k (rep u) = 1 :=
  (FDRep.isoToLinearEquiv eu).finrank_eq.symm.trans (Module.finrank_self k)

include h in
/-- A nontrivial group has more than one label. -/
theorem one_lt_card_of_nontrivial [Nontrivial G] : 1 < Fintype.card M := by
  obtain ⟨u, ⟨eu⟩, -⟩ := existsUnique_iso_tensorUnit rep h
  by_contra hle
  have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hle)
  have hsum := sum_sq_finrank_of_isLabelling rep h
  have huniv : (Finset.univ : Finset M) = {u} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ u, fun c _ => Subsingleton.elim c u⟩
  rw [huniv, Finset.sum_singleton, finrank_of_iso_tensorUnit rep u eu, one_pow] at hsum
  exact absurd hsum.symm (Finite.one_lt_card (α := G)).ne'

include h in
/-- A group of order two has exactly two labels. -/
theorem card_eq_two_of_natCard_eq_two (hG : Nat.card G = 2) : Fintype.card M = 2 := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; norm_num)
  have h1 := one_lt_card_of_nontrivial rep h
  have hsum := sum_sq_finrank_of_isLabelling rep h
  have hle : Fintype.card M ≤ ∑ c : M, Module.finrank k (rep c) ^ 2 := by
    rw [Fintype.card, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun c _ => Nat.one_le_pow _ _ (finrank_pos_of_isLabelling rep h c)
  omega

/-- For a group of order two the fusion rules are those of a group: for two labels `a` and `b`
exactly one fusion space `V_c^{ab}` is a line, and the others are zero. -/
theorem existsUnique_finrank_fusionTheory_eq_one (hG : Nat.card G = 2) (a b : M) :
    ∃! c, Module.finrank k ((fusionTheory rep h).1 a b c) = 1 := by
  have hcard := card_eq_two_of_natCard_eq_two rep h hG
  have hsum := sum_sq_finrank_of_isLabelling rep h
  have hle : ∀ c, 1 ≤ Module.finrank k (rep c) ^ 2 := fun c =>
    Nat.one_le_pow _ _ (finrank_pos_of_isLabelling rep h c)
  have hone : ∀ c, Module.finrank k (rep c) = 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨c₀, hc₀⟩ := hne
    have h2 : 2 ≤ Module.finrank k (rep c₀) := by
      have := finrank_pos_of_isLabelling rep h c₀
      omega
    have hlt : ∑ c : M, 1 < ∑ c : M, Module.finrank k (rep c) ^ 2 :=
      Finset.sum_lt_sum (fun c _ => hle c) ⟨c₀, Finset.mem_univ c₀, by nlinarith⟩
    rw [hsum, hG, Finset.sum_const, Finset.card_univ, hcard] at hlt
    simp at hlt
  have hfus := sum_finrank_fusionTheory rep h a b
  simp only [hone, one_mul] at hfus
  obtain ⟨c, -, hc⟩ : ∃ c ∈ Finset.univ, Module.finrank k ((fusionTheory rep h).1 a b c) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hfus
    exact zero_ne_one hfus
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun c => Module.finrank k ((fusionTheory rep h).1 a b c)) (Finset.mem_univ c)
  rw [hfus] at hsplit
  have hc1 : Module.finrank k ((fusionTheory rep h).1 a b c) = 1 := by omega
  refine ⟨c, hc1, fun c' hc' => ?_⟩
  by_contra hne
  have hmem : c' ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c'⟩
  have := Finset.single_le_sum (f := fun c => Module.finrank k ((fusionTheory rep h).1 a b c))
    (fun _ _ => Nat.zero_le _) hmem
  simp only [hc'] at this
  omega

/-- Over the complex numbers the group with two elements has exactly two labels. -/
theorem card_eq_two_zmod_two (rep : M → FDRep ℂ (Multiplicative (ZMod 2)))
    (h : fusionTheory.IsLabelling rep) : Fintype.card M = 2 :=
  card_eq_two_of_natCard_eq_two rep h (by simp [Nat.card_eq_fintype_card])

end Dimensions

/-! ### The group with two elements -/

section SignGroup

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- The two irreducible representations of the group `ℤˣ = {1, -1}`: the trivial one for
`false` and the sign for `true`. -/
def boolRep : Bool → FDRep k ℤˣ
  | false => 𝟙_ (FDRep k ℤˣ)
  | true => signRep k

/-- The trivial representation and the sign representation are a labelling of the irreducible
representations of the group with two elements. -/
theorem isLabelling_boolRep : fusionTheory.IsLabelling (boolRep k) := by
  have hsimple : ∀ a, Simple (boolRep k a) := by
    rintro (_ | _)
    · exact simple_tensorUnit
    · exact simple_signRep k
  have hne : ∀ a b, Nonempty (boolRep k a ≅ boolRep k b) → a = b := by
    rintro (_ | _) (_ | _) ⟨e⟩
    · rfl
    · exact absurd ⟨e⟩ (not_nonempty_tensorUnit_iso_signRep k)
    · exact absurd ⟨e.symm⟩ (not_nonempty_tensorUnit_iso_signRep k)
    · rfl
  refine ⟨hsimple, fun X hX => ?_⟩
  obtain ⟨n, rep, h⟩ := exists_isLabelling k ℤˣ
  have hcard : Fintype.card (Fin n) = 2 :=
    card_eq_two_of_natCard_eq_two rep h (by simp [Nat.card_eq_fintype_card])
  obtain ⟨u, ⟨eu⟩, -⟩ := h.2 _ (hsimple false)
  obtain ⟨s, ⟨es⟩, -⟩ := h.2 _ (hsimple true)
  have hus : u ≠ s := by
    rintro rfl
    exact Bool.false_ne_true (hne _ _ ⟨eu ≪≫ es.symm⟩)
  obtain ⟨c, ⟨ec⟩, -⟩ := h.2 X hX
  have hc : c = u ∨ c = s := by
    by_contra hcon
    push Not at hcon
    have h3 : ({u, s, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hus, hcon.1.symm]),
        Finset.card_insert_of_notMem (by simpa using hcon.2.symm), Finset.card_singleton]
    have := Finset.card_le_univ ({u, s, c} : Finset (Fin n))
    omega
  have hex : ∃ a, Nonempty (X ≅ boolRep k a) := by
    rcases hc with rfl | rfl
    · exact ⟨false, ⟨ec ≪≫ eu.symm⟩⟩
    · exact ⟨true, ⟨ec ≪≫ es.symm⟩⟩
  obtain ⟨a, ⟨ea⟩⟩ := hex
  exact ⟨a, ⟨ea⟩, fun b ⟨eb⟩ => hne _ _ ⟨eb.symm ≪≫ ea⟩⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The characters of the two representations: the trivial character and the sign. -/
theorem character_boolRep (a : Bool) (g : ℤˣ) :
    (boolRep k a).character g = if a then ((g : ℤ) : k) else 1 := by
  cases a
  · exact character_tensorUnit k ℤˣ g
  · exact character_signRep k g

/-- The fusion rules of the group with two elements: the fusion space `V_c^{ab}` is a line when
`c` is the sum of `a` and `b` in `ℤ/2`, the exclusive or of the two labels, and zero
otherwise. -/
theorem finrank_fusionTheory_boolRep (a b c : Bool) :
    Module.finrank k ((fusionTheory (boolRep k) (isLabelling_boolRep k)).1 a b c) =
      if c = xor a b then 1 else 0 := by
  have hinv : Invertible (Nat.card ℤˣ : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcard : (Nat.card ℤˣ : k) = 2 := by simp [Nat.card_eq_fintype_card]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have key := FDRep.scalar_product_char_eq_finrank_equivariant (boolRep k c)
    (boolRep k a ⊗ boolRep k b)
  rw [hcard, huniv, Finset.sum_pair (by decide), FDRep.char_tensor] at key
  simp only [Pi.mul_apply, character_boolRep, inv_one, inv_neg] at key
  have hk : (Module.finrank k (boolRep k c ⟶ boolRep k a ⊗ boolRep k b) : k) =
      ((if c = xor a b then 1 else 0 : ℕ) : k) := by
    rw [← key]
    cases a <;> cases b <;> cases c <;> norm_num
  exact_mod_cast hk

/-- The 6j-symbol of the group with two elements at four sign labels is `1`: the F-move carries
the left tree `φ ⊗ ψ`, with `ψ : 𝟙 ⟶ sign ⊗ sign` and `φ : sign ⟶ 𝟙 ⊗ sign`, to the right tree
with the same `ψ` and with `φ` carried from `𝟙 ⊗ sign` to `sign ⊗ 𝟙` by the unit isomorphisms. -/
theorem fMove_boolRep_true (φ : boolRep k true ⟶ boolRep k false ⊗ boolRep k true)
    (ψ : boolRep k false ⟶ boolRep k true ⊗ boolRep k true) :
    fusionTheory.fMove (boolRep k) (isLabelling_boolRep k) true true true true
        (DirectSum.lof k Bool (fun e => fusionTheory.space (boolRep k) e true true ⊗[k]
          fusionTheory.space (boolRep k) true true e) false (φ ⊗ₜ[k] ψ)) =
      DirectSum.lof k Bool (fun f => fusionTheory.space (boolRep k) true f true ⊗[k]
        fusionTheory.space (boolRep k) true true f) false
          ((φ ≫ (λ_ (boolRep k true)).hom ≫ (ρ_ (boolRep k true)).inv) ⊗ₜ[k] ψ) := by
  apply (fusionTheory.bijective_rightTree (boolRep k) (isLabelling_boolRep k) true true true
    true).1
  rw [rightTree_fMove_lof_tmul, rightTree_lof_tmul]
  exact (congrArg (φ ≫ ·) (whiskerRight_comp_associator_signRep k ψ)).trans
    ((Category.assoc φ _ _).trans (congrArg (φ ≫ ·) (Category.assoc _ _ _))).symm

omit [IsAlgClosed k] [CharZero k] in
/-- The braiding of two sign labels is `1`: the braiding move fixes every vector of the fusion
spaces of `sign ⊗ sign`.  These are the representations of the group with two elements, not the
super vector spaces, where the value would be `-1`. -/
theorem rMove_boolRep_true (c : Bool) (ψ : boolRep k c ⟶ boolRep k true ⊗ boolRep k true) :
    fusionTheory.rMove (boolRep k) true true c ψ = ψ := by
  ext v
  exact comm_line_apply k (ψ.hom.hom.hom v)

end SignGroup

/-! ### The trivial group -/

section TrivialGroup

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (G : Type u) [Group G] [Finite G]
  [Subsingleton G]

/-- The family with the one label `()`, represented by the trivial representation. -/
def unitRep : Unit → FDRep k G := fun _ => 𝟙_ (FDRep k G)

/-- Over the trivial group the trivial representation alone is a labelling. -/
theorem isLabelling_unitRep : fusionTheory.IsLabelling (unitRep k G) :=
  ⟨fun _ => simple_tensorUnit, fun X _ =>
    ⟨(), nonempty_iso_tensorUnit_of_simple X, fun _ _ => rfl⟩⟩

/-- The basis vector of the fusion space of the trivial group: the inverse of the unit
isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
def unitVector : fusionTheory.space (unitRep k G) () () () :=
  (λ_ (𝟙_ (FDRep k G))).inv

/-- The 6j-symbol of the trivial group is `1`: the F-move fixes the tree of two basis vectors. -/
theorem fMove_unitRep :
    fusionTheory.fMove (unitRep k G) (isLabelling_unitRep k G) () () () () (DirectSum.lof k Unit
      (fun e => fusionTheory.space (unitRep k G) e () () ⊗[k]
        fusionTheory.space (unitRep k G) () () e) () (unitVector k G ⊗ₜ[k] unitVector k G)) =
      DirectSum.lof k Unit (fun f => fusionTheory.space (unitRep k G) () f () ⊗[k]
        fusionTheory.space (unitRep k G) () () f) () (unitVector k G ⊗ₜ[k] unitVector k G) := by
  apply (fusionTheory.bijective_rightTree (unitRep k G) (isLabelling_unitRep k G) () () () ()).1
  rw [rightTree_fMove_lof_tmul, rightTree_lof_tmul]
  show (λ_ (𝟙_ (FDRep k G))).inv ≫ ((λ_ (𝟙_ (FDRep k G))).inv ▷ 𝟙_ (FDRep k G)) ≫
    (α_ (𝟙_ (FDRep k G)) (𝟙_ (FDRep k G)) (𝟙_ (FDRep k G))).hom =
      (λ_ (𝟙_ (FDRep k G))).inv ≫ (𝟙_ (FDRep k G) ◁ (λ_ (𝟙_ (FDRep k G))).inv)
  monoidal

omit [IsAlgClosed k] [CharZero k] [Finite G] [Subsingleton G] in
/-- The braiding is trivial on the vacuum: exchanging the two factors fixes the basis vector. -/
theorem rMove_unitRep :
    fusionTheory.rMove (unitRep k G) () () () (unitVector k G) = unitVector k G := by
  show (λ_ (𝟙_ (FDRep k G))).inv ≫ (β_ (𝟙_ (FDRep k G)) (𝟙_ (FDRep k G))).hom =
    (λ_ (𝟙_ (FDRep k G))).inv
  rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]

end TrivialGroup

end RepFusionTheorySanity

end
