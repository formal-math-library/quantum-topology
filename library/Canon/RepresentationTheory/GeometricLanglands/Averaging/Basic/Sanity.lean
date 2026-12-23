import Canon.RepresentationTheory.GeometricLanglands.Averaging.Basic
import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra.Support.Sanity
import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants
import Canon.Lemmas.ComplementaryLemmas.DirectedPseudoColimit.AllFamilies
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Published2.Bicolimit.Sanity
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

universe v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear

namespace CategoryTheory.AveragingSanity

section Invariants

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] {𝒯 : Type u₂} [Category.{v₂} 𝒯]
  {C : Type u₃} [Category.{v₃} C] [MonoidalLeftAction 𝒜 C] [MonoidalLeftAction 𝒜 𝒯]

/-- Characterisation: every object `F` of `C^H` is equivariant, `a ⊙ F(t) ≅ F(a ⊙ t)` for all
`a`, `t`: the comparison is invertible, not merely lax.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakInvariants_equivariance (F : WeakInvariants 𝒜 𝒯 C) (a : 𝒜) (t : 𝒯) :
    Nonempty (a ⊙ₗ F.functor.obj t ≅ F.functor.obj (a ⊙ₗ t)) :=
  ⟨Functor.LeftLinear.μₗIso F.functor a t⟩

/-- Characterisation: a morphism `f : F ⟶ G` of `C^H`, read through `oblv` at `t` and at `a ⊙ t`,
commutes with the equivariance isomorphisms of `F` and `G`.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakInvariants_hom_comm {F G : WeakInvariants 𝒜 𝒯 C} (f : F ⟶ G) (a : 𝒜) (t : 𝒯) :
    a ⊴ₗ (WeakInvariants.oblv t).map f ≫ μₗ G.functor a t =
      μₗ F.functor a t ≫ (WeakInvariants.oblv (a ⊙ₗ t)).map f :=
  f.comm a t

/-- Characterisation: `Av_*` is the right adjoint of `oblv`,
`Hom_C(oblv F, c) ≃ Hom_{C^H}(F, Av_* c)` (the left adjoint `Av_!` would give the other order).
Catalogue: rt-con-l-s-averaging-functor. -/
theorem averaging_homEquiv {t₀ : 𝒯} (A : Averaging 𝒜 𝒯 C t₀) (F : WeakInvariants 𝒜 𝒯 C) (c : C) :
    Nonempty ((F.functor.obj t₀ ⟶ c) ≃ (F ⟶ A.av.obj c)) :=
  ⟨A.adj.homEquiv F c⟩

/-- Characterisation: `Av_*` is unique up to iso, as the right adjoint of `oblv`.
Catalogue: rt-con-l-s-averaging-functor. -/
theorem averaging_av_unique {t₀ : 𝒯} (A A' : Averaging 𝒜 𝒯 C t₀) : Nonempty (A.av ≅ A'.av) :=
  ⟨A.adj.rightAdjointUniq A'.adj⟩

end Invariants

section Coinvariants

variable {k : Type u} [Field k] {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [MonoidalCategory 𝒜]
  {𝒯 : Type (u + 1)} [Category.{u} 𝒯] [Preadditive 𝒯] [Linear k 𝒯] [MonoidalRightAction 𝒜 𝒯]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalLeftAction 𝒜 C]

/-- Characterisation: in `C_H` the right action on `𝒯` is traded for the left action on `C`,
`(t ⊙ a) ⊠ c ≅ t ⊠ (a ⊙ c)`.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakCoinvariants_balance (Q : WeakCoinvariants k 𝒜 𝒯 C) (t : 𝒯) (a : 𝒜) (c : C) :
    Nonempty ((Q.functor.functor.obj (t ⊙ᵣ a)).obj c ≅ (Q.functor.functor.obj t).obj (a ⊙ₗ c)) :=
  ⟨Q.functor.balancing t a c⟩

/-- Characterisation: `C_H` is determined up to equivalence.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakCoinvariants_unique (Q Q' : WeakCoinvariants k 𝒜 𝒯 C) :
    Nonempty (Q.carrier ≌ Q'.carrier) := by
  obtain ⟨e, -, -⟩ := Q.isUniversal.exists_equivalence Q'.isUniversal
  exact ⟨e⟩

variable (k) in
/-- Degenerate: for the trivial group over a point, `QCoh(H) = QCoh(pt) = Vect`, the coinvariants of
a linear category `C` with colimits are `C` itself (`C_1 = C`), with `V ⊠ c = V ⊙ c`.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakCoinvariants_trivialGroup [MonoidalLeftAction (ModuleCat.{u} k) C]
    (hC : IsLocallyPresentable.{u} C)
    (h : PrTensor.IsCocontinuousBilinear k (curriedAction (ModuleCat.{u} k) C)) :
    ∃ Q : WeakCoinvariants k (ModuleCat.{u} k) (ModuleCat.{u} k) C, Q.carrier = C :=
  ⟨⟨C, _, PrTensor.isRelativeDeligneKellyProduct_ofLeftAction hC h⟩, rfl⟩

end Coinvariants

section Diagonalizable

open ComplementaryLemmas.GradedCoinvariants

attribute [local instance] rightAction leftAction

variable (k : Type u) [Field k] (A : Type) [Group A]

/-- A real example: the group scheme `H` over a field that is diagonalizable with the group `A` of
characters. `QCoh(H)` with convolution is the category of representations of `A`. If `H` acts
trivially on `Vect`, then `C_H` is the category of `A`-graded vector spaces, so `Rep(H)`.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakCoinvariants_diagonalizable :
    ∃ Q : WeakCoinvariants k (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k) (ModuleCat.{u} k),
      Q.carrier = (Discrete A ⥤ ModuleCat.{u} k) :=
  ⟨relativeProduct k A, rfl⟩

/-- Non-instance: `C_H` is more than the objects `t ⊠ c`. In the coinvariants of `Vect` under the
trivial action of a diagonalizable group that is not trivial, some object is none of them, so the
naive quotient `Vect` is wrong.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakCoinvariants_exists_not_pure [Nontrivial A]
    (Q : WeakCoinvariants k (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k) (ModuleCat.{u} k)) :
    ∃ X : Q.carrier, ∀ V W, IsEmpty ((Q.functor.functor.obj V).obj W ≅ X) := by
  obtain ⟨e, he, ⟨i⟩⟩ := Q.isUniversal.exists_equivalence (relativeProduct k A).isUniversal
  refine ⟨e.inverse.obj ((PrTensorLemmas.familySingle (1 : A)).obj (𝟙_ (ModuleCat.{u} k))),
    fun V W => ⟨fun j => (isEmpty_iso_line k A V W).false ?_⟩⟩
  exact ((TensorCat.BalancedFunctor.functorIso i).symm.app V).app W ≪≫ e.functor.mapIso j ≪≫
    e.counitIso.app _

end Diagonalizable

section Shear

variable {k : Type u} [Field k] (D : GmGradedCategory.{u, v, u₁} k)

/-- Unshearing on lines is `k(n)[m] ↦ k(n)[m - n]`.
Catalogue: rt-def-shearing-graded-categories. -/
theorem unshear_apply (a : ℤ × ℤ) :
    GmGradedCategory.unshearAddEquiv.toAddMonoidHom a = (a.1 - a.2, a.2) :=
  rfl

/-- Test (6.3.2): on `D♯` the weight-one line `k(1)` acts as `k(1)♭ = k(1)[-1]` acts on `D`.
Catalogue: rt-def-shearing-graded-categories. -/
theorem shear_twist_one :
    Nonempty (shiftFunctor D.shear.carrier ((0 : ℤ), (1 : ℤ)) ≅
      shiftFunctor D.carrier ((-1 : ℤ), (1 : ℤ))) :=
  ⟨pullbackShiftIso D.carrier GmGradedCategory.unshearAddEquiv.toAddMonoidHom ((0 : ℤ), (1 : ℤ))
    ((-1 : ℤ), (1 : ℤ)) (by rw [unshear_apply]; norm_num)⟩

/-- Shearing leaves the cohomological shift alone: on `D♯` the line `k[1]` acts as on `D`.
Catalogue: rt-def-shearing-graded-categories. -/
theorem shear_shift_one :
    Nonempty (shiftFunctor D.shear.carrier ((1 : ℤ), (0 : ℤ)) ≅
      shiftFunctor D.carrier ((1 : ℤ), (0 : ℤ))) :=
  ⟨pullbackShiftIso D.carrier GmGradedCategory.unshearAddEquiv.toAddMonoidHom ((1 : ℤ), (0 : ℤ))
    ((1 : ℤ), (0 : ℤ)) (by rw [unshear_apply]; norm_num)⟩

end Shear

section RatLines

open GmCategory.RatLines

/-- On the lines of `Rep(𝔾_m)` over `ℚ`: in `Rep(𝔾_m)♯` the weight-`n` twist sends
`ℚ⟨a⟩` to `ℚ⟨a + (-n, n)⟩`.
Catalogue: rt-def-shearing-graded-categories. -/
theorem linesGraded_shear_twist_deg (a : ℤ × ℤ) (n : ℤ) :
    Line.deg ((shiftFunctor linesGraded.shear.carrier ((0 : ℤ), n)).obj (⟨a⟩ : Line)) =
      a + (-n, n) := by
  change a + ((0 : ℤ) - n, n) = a + (-n, n)
  rw [zero_sub]

/-- Test (6.3.6) on `Vect`: in the underlying category of `Vect♯`, `oblv(ℚ(1)[-1])` and
`oblv(ℚ(0)[0])` are isomorphic: `Vect♯` forgets `k(1)♭ = k(1)[-1]`.
Catalogue: rt-def-shearing-categories-gm-action. -/
theorem ratGmCategory_shear_oblv_iso :
    Nonempty (ratGmCategory.shear.underlying.oblv.obj (⟨((-1 : ℤ), (1 : ℤ))⟩ : Line) ≅
      ratGmCategory.shear.underlying.oblv.obj (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)) :=
  ⟨ratGmCategory.shear.underlying.oblv.mapIso
      (eqIso (by exact ((linesGraded_shear_twist_deg ((0 : ℤ), (0 : ℤ)) 1).trans
        (by norm_num)).symm)) ≪≫
    (ratGmCategory.shear.underlying.twist 1).app (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)⟩

/-- Non-instance (6.3.6): shearing changes the underlying category: in that of `Vect♯`,
`oblv(ℚ(1)[0])` and `oblv(ℚ(0)[0])` are not isomorphic (in `Vect` they are,
`ratGmCategory_oblv_iso`): every summand `Hom(ℚ(1)[0], ℚ(n)[-n])` vanishes.
Catalogue: rt-def-shearing-categories-gm-action. -/
theorem ratGmCategory_shear_oblv_not_iso :
    ¬ Nonempty (ratGmCategory.shear.underlying.oblv.obj (⟨((0 : ℤ), (1 : ℤ))⟩ : Line) ≅
      ratGmCategory.shear.underlying.oblv.obj (⟨((0 : ℤ), (0 : ℤ))⟩ : Line)) := by
  rintro ⟨e⟩
  have hzero : e.hom = 0 := DFinsupp.ext fun n => hom_ext (by
    refine (val_eq_zero _ fun h => ?_).trans (val_eq_zero _ fun h => ?_).symm <;>
    · have h1 := congrArg (fun p : ℤ × ℤ => p.1) h
      have h2 := congrArg (fun p : ℤ × ℤ => p.2) h
      change (0 : ℤ) = 0 + (0 - n) at h1
      change (1 : ℤ) = 0 + n at h2
      omega)
  have hid := e.hom_inv_id
  rw [hzero, Limits.zero_comp] at hid
  let X : linesGraded.shear.carrier := (⟨((0 : ℤ), (1 : ℤ))⟩ : Line)
  have h0 := congrArg (fun v : DirectSum ℤ (fun n => ShiftedHom X X ((0 : ℤ), n)) => v 0) hid
  change (0 : DirectSum ℤ (fun n => ShiftedHom X X ((0 : ℤ), n))) 0 =
    (DirectSum.lof ℚ ℤ (fun n => ShiftedHom X X ((0 : ℤ), n)) 0
      (ShiftedHom.mk₀ ((0 : ℤ), (0 : ℤ)) rfl (𝟙 X)) : DirectSum ℤ _) 0 at h0
  rw [DirectSum.zero_apply, DirectSum.lof_apply,
    ← ShiftedHom.mk₀_zero (C := linesGraded.shear.carrier) X X ((0 : ℤ), (0 : ℤ)) rfl] at h0
  have h1 := congrArg val ((ShiftedHom.homEquiv (C := linesGraded.shear.carrier) (X := X)
    (Y := X) ((0 : ℤ), (0 : ℤ)) rfl).injective h0)
  exact zero_ne_one h1

/-- Test (equivariantization, BZSV §6.3.5): `Vect^{𝔾_m} ≅ Rep(𝔾_m)` keeps weights: `ℚ(1)` and
`ℚ(0)` are not isomorphic in the equivariantization of `Vect` (their images in `Vect` are).
Catalogue: rt-def-equivariantization-2. -/
theorem ratGmCategory_invariants_not_iso :
    ¬ Nonempty (((⟨((0 : ℤ), (1 : ℤ))⟩ : Line) : ratGmCategory.invariants.carrier) ≅
      ((⟨((0 : ℤ), (0 : ℤ))⟩ : Line) : ratGmCategory.invariants.carrier)) := by
  rintro ⟨e⟩
  let e' : (⟨((0 : ℤ), (1 : ℤ))⟩ : Line) ≅ ⟨((0 : ℤ), (0 : ℤ))⟩ := e
  have h := congrArg val e'.hom_inv_id
  rw [val_comp, val_eq_zero e'.hom (by simp), zero_mul] at h
  exact zero_ne_one h

end RatLines

section Stabilized

/-- The family `α ↦` the constant functor at `op α` in `ℕᵒᵖ`, whose transitions
`op α' ⟶ op α` are not invertible for `α < α'`. -/
def neverStable : ℕᵒᵖ ⥤ Discrete PUnit.{1} ⥤ ℕᵒᵖ :=
  Functor.const _

/-- Non-instance: a directed family that never stabilizes admits no stabilized average.
Catalogue: rt-con-construction-functor-av. -/
theorem neverStable_not_stabilized
    (S : StabilizedAverage (I := ℕ) (E := ℕᵒᵖ) (𝟭 (Discrete PUnit.{1})))
    (hS : S.av = neverStable) : False := by
  obtain ⟨α₀, h⟩ := S.stabilizes ⟨PUnit.unit⟩
  have : IsIso ((S.av.map (homOfLE (Nat.le_succ α₀)).op).app ⟨PUnit.unit⟩) :=
    h (homOfLE (Nat.le_succ α₀)).op
  have f := inv ((S.av.map (homOfLE (Nat.le_succ α₀)).op).app ⟨PUnit.unit⟩)
  rw [hS] at f
  exact absurd (leOfHom f.unop : α₀ + 1 ≤ α₀) (by omega)

/-- Degenerate: a constant family (identity transitions) stabilizes at once, and its average on
the trivial quotient is the common value.
Catalogue: rt-con-construction-functor-av. -/
theorem constant_stabilized {C E : Type u} [Category.{v} C] [Category.{v} E] (F : C ⥤ E) :
    ∃ S : StabilizedAverage (I := ℕ) (𝟭 C), S.lift = F :=
  ⟨{ av := (Functor.const ℕᵒᵖ).obj F
     stabilizes := fun c => ⟨0, fun _ _ => IsIso.id (F.obj c)⟩
     isLocalization := ⟨MorphismProperty.isomorphisms C, inferInstance⟩
     lift := F
     threshold := fun _ => 0
     liftIso := fun _ _ _ => Iso.refl _
     liftIso_natural := fun _ _ _ _ => by
       simp only [Functor.id_obj, Functor.id_map, Functor.const_obj_obj, Iso.refl_hom,
         Category.comp_id, Category.id_comp]
     liftIso_transition := fun _ _ _ _ _ => Category.comp_id _ }, rfl⟩

/-- Characterisation: for EVERY stabilized average of a constant family `F` (identity transitions)
over `q = 𝟭`, the average `Φ^Av` is isomorphic to `F` as a functor, not only objectwise.
Catalogue: rt-con-construction-functor-av. -/
theorem stabilizedAverage_lift_const {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    {C E : Type u} [Category.{v} C] [Category.{v} E] (F : C ⥤ E)
    (S : StabilizedAverage (I := I) (E := E) (𝟭 C)) (hav : S.av = (Functor.const Iᵒᵖ).obj F) :
    Nonempty (S.lift ≅ F) := by
  revert hav
  obtain ⟨av, -, -, lift, θ, ι, hnat, htrans⟩ := S
  intro hav
  dsimp only at hav
  subst hav
  have hι : ∀ (c : C) {α : I} (h : θ c ≤ α), (ι c h).hom = (ι c le_rfl).hom := fun c α h => by
    rw [← htrans c le_rfl h]
    exact (Category.comp_id _).symm
  refine ⟨NatIso.ofComponents (fun c => ι c le_rfl) fun {c c'} f => ?_⟩
  obtain ⟨α, hα, hα'⟩ := directed_of (· ≤ ·) (θ c) (θ c')
  have := hnat f hα hα'
  rw [hι c hα, hι c' hα'] at this
  exact this

/-- Characterisation: `Φ^Av` is determined by the family: two stabilized averages of the same family
(the same functor `α ↦ Φ_α`) over a quotient `q` have isomorphic lifts. This holds over every
localization `q`, including non-full ones (loops of `Q` outside the image of `q`), where the lift is
not pinned by its values on `q c` and `q f` alone.
Catalogue: rt-con-construction-functor-av. -/
theorem stabilizedAverage_lift_unique {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    {C : Type u₁} [Category.{v₁} C] {Q : Type u₂} [Category.{v₂} Q] {E : Type u₃}
    [Category.{v₃} E] {q : C ⥤ Q} (S S' : StabilizedAverage (I := I) (E := E) q)
    (hav : S.av = S'.av) :
    Nonempty (S.lift ≅ S'.lift) := by
  obtain ⟨W, hW⟩ := S.isLocalization
  revert hav
  obtain ⟨av, -, -, L, θ, ι, hnat, htrans⟩ := S
  obtain ⟨av', -, -, L', θ', ι', hnat', htrans'⟩ := S'
  intro hav
  dsimp only at hav hW ⊢
  subst hav
  have hind : ∀ (c : C) {α β : I} (h : θ c ≤ α) (h' : θ' c ≤ α) (k : θ c ≤ β) (k' : θ' c ≤ β),
      (ι c h).hom ≫ (ι' c h').inv = (ι c k).hom ≫ (ι' c k').inv := by
    have step : ∀ (c : C) {α γ : I} (h : θ c ≤ α) (h' : θ' c ≤ α) (hαγ : α ≤ γ),
        (ι c h).hom ≫ (ι' c h').inv =
          (ι c (h.trans hαγ)).hom ≫ (ι' c (h'.trans hαγ)).inv := fun c α γ h h' hαγ => by
      rw [← htrans c h hαγ, Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq, ← htrans' c h' hαγ, Iso.inv_hom_id_assoc]
    intro c α β h h' k k'
    obtain ⟨γ, hαγ, hβγ⟩ := directed_of (· ≤ ·) α β
    rw [step c h h' hαγ, step c k k' hβγ]
  let α : C → I := fun c => (directed_of (· ≤ ·) (θ c) (θ' c)).choose
  have hα : ∀ c, θ c ≤ α c := fun c => (directed_of (· ≤ ·) (θ c) (θ' c)).choose_spec.1
  have hα' : ∀ c, θ' c ≤ α c := fun c => (directed_of (· ≤ ·) (θ c) (θ' c)).choose_spec.2
  let e : q ⋙ L ≅ q ⋙ L' := NatIso.ofComponents (fun c => ι c (hα c) ≪≫ (ι' c (hα' c)).symm)
    fun {c c'} f => by
      obtain ⟨β₁, h₁, h₂⟩ := directed_of (· ≤ ·) (θ c) (θ' c)
      obtain ⟨β₂, h₃, h₄⟩ := directed_of (· ≤ ·) (θ c') (θ' c')
      obtain ⟨β, hβ₁, hβ₂⟩ := directed_of (· ≤ ·) β₁ β₂
      have e₁ := hind c (hα c) (hα' c) (h₁.trans hβ₁) (h₂.trans hβ₁)
      have e₂ := hind c' (hα c') (hα' c') (h₃.trans hβ₂) (h₄.trans hβ₂)
      simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom]
      rw [e₁, e₂, ← Category.assoc, hnat f (h₁.trans hβ₁) (h₃.trans hβ₂), Category.assoc,
        Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hnat' f (h₂.trans hβ₁) (h₄.trans hβ₂),
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨(Localization.fullyFaithfulWhiskeringLeft q W E).preimageIso e⟩

end Stabilized

section CoCategory

open ComplementaryLemmas.DirectedPseudoColimit
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Characterisation: the co-category is determined up to equivalence by the system.
Catalogue: rt-con-tautological-functor-co-co-category. -/
theorem directedColimitCat_unique {𝒰 : Type u₁} [Preorder 𝒰] [IsDirected 𝒰 (· ≤ ·)]
    {D : LocallyDiscrete 𝒰 ⥤ᵖ Cat.{v, u}} (S S' : DirectedColimitCat D) :
    Nonempty (CategoryTheory.Equivalence S.carrier S'.carrier) := by
  obtain ⟨e⟩ := Published2.BicolimitSanity.nonempty_equivalence S.isBicolimit S'.isBicolimit
  exact ⟨.mk e.hom.toFunctor e.inv.toFunctor (Cat.Hom.toNatIso e.unit) (Cat.Hom.toNatIso e.counit)⟩

section Stages

variable {𝒰 : Type u} [Preorder 𝒰] [IsDirected 𝒰 (· ≤ ·)] {D : LocallyDiscrete 𝒰 ⥤ᵖ Cat.{u, u}}

variable (D) in
/-- Existence: each directed system of small categories has a co-category.
Catalogue: rt-con-tautological-functor-co-co-category. -/
theorem directedColimitCat_exists : Nonempty (DirectedColimitCat D) :=
  ⟨⟨_, _, Published2.PseudoColimit.isBicolimit_cocone D⟩⟩

/-- Characterisation: each object of the co-category comes from a stage.
Catalogue: rt-con-tautological-functor-co-co-category. -/
theorem directedColimitCat_exists_obj (S : DirectedColimitCat D) (X : S.carrier) :
    ∃ (U : 𝒰) (x : D.obj ⟨U⟩), Nonempty ((leg S.ι U).obj x ≅ X) :=
  ((isBicolimit_iff S.ι).1 S.isBicolimit).1 X

/-- Characterisation (Homs are colimits of Homs): a morphism between objects that come from a stage
`U` is one of a later stage `V`, and two morphisms of `U` agree in the co-category if and only if
they agree at a later stage.
Catalogue: rt-con-tautological-functor-co-co-category. -/
theorem directedColimitCat_hom (S : DirectedColimitCat D) {U : 𝒰} (x y : D.obj ⟨U⟩) :
    (∀ f : (leg S.ι U).obj x ⟶ (leg S.ι U).obj y,
      ∃ (V : 𝒰) (h : U ≤ V) (g : (push D h).obj x ⟶ (push D h).obj y),
        f = (legIso S.ι h).inv.app x ≫ (leg S.ι V).map g ≫ (legIso S.ι h).hom.app y) ∧
    ∀ g g' : x ⟶ y, (leg S.ι U).map g = (leg S.ι U).map g' ↔
      ∃ (V : 𝒰) (h : U ≤ V), (push D h).map g = (push D h).map g' := by
  obtain ⟨-, h₁, h₂⟩ := (isBicolimit_iff S.ι).1 S.isBicolimit
  refine ⟨fun f => ?_, fun g g' => ⟨h₁ U x y g g', fun ⟨V, h, e⟩ => ?_⟩⟩
  · obtain ⟨V, h, g, e⟩ := h₂ U x y f
    exact ⟨V, h, g, by rw [← e, Iso.inv_hom_id_app_assoc]⟩
  · rw [← cancel_epi ((legIso S.ι h).hom.app x)]
    exact ((legIso S.ι h).hom.naturality g).symm.trans ((congrArg (fun m =>
      (leg S.ι V).map m ≫ (legIso S.ι h).hom.app y) e).trans ((legIso S.ι h).hom.naturality g'))

end Stages

/-- A small model of the category of finite-dimensional vector spaces. -/
abbrev FinVect (k : Type) [Field k] : Type := SmallModel.{0} (FGModuleCat.{0} k)

/-- A real example: a disjoint union `X` of points, with the finite subsets `A` as its
quasi-compact opens. The compact objects of `D-mod(A)` are the families of finite-dimensional vector
spaces supported in `A`, the transitions extend them by zero, and the co-category is that of the
families with finite support.
Catalogue: rt-con-tautological-functor-co-co-category. -/
theorem directedColimitCat_points (X k : Type) [Field k] :
    ∃ S : DirectedColimitCat (Graded.system X (FinVect k)).toPseudofunctor',
      S.carrier = Cat.of (Graded.finiteSupport X (FinVect k)).FullSubcategory :=
  ⟨⟨_, _, Graded.isBicolimit_cocone_vectorSpaces X k⟩, rfl⟩

/-- Non-instance: the co-category is the colimit of the `D(U)`, not their limit. For infinitely many
points it is not equivalent to the category of all families.
Catalogue: rt-con-tautological-functor-co-co-category. -/
theorem directedColimitCat_points_ne_limit (X k : Type) [Infinite X] [Field k]
    (S : DirectedColimitCat (Graded.system X (FinVect k)).toPseudofunctor') :
    IsEmpty (CategoryTheory.Equivalence S.carrier (X → FinVect k)) := by
  obtain ⟨e⟩ := directedColimitCat_unique S ⟨_, _, Graded.isBicolimit_cocone_vectorSpaces X k⟩
  exact ⟨fun e' => (Graded.isEmpty_equivalence_vectorSpaces X k).false (e.symm.trans e')⟩

end CoCategory

section Z2

/-- `ℤ/2`, multiplicatively. -/
abbrev G₂ : Type := Multiplicative (ZMod 2)

/-- The point, the trivial module category `QCoh(pt)`. -/
abbrev Pt : Type 1 := Discrete PUnit.{2}

/-- `ℤ/2` acts trivially on the point, on the left. -/
@[reducible] def ptLeft : MonoidalLeftAction (Discrete G₂) Pt where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- `ℤ/2` acts trivially on `Type`. -/
@[reducible] def typeLeft : MonoidalLeftAction (Discrete G₂) (Type) where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

attribute [local instance] ptLeft typeLeft

/-- Non-instance: the quotient `pt → Bℤ/2` of the point by `ℤ/2` is not a localization (the identity
of `Bℤ/2` and the functor killing the loops agree after it), so no stabilized average lives over it
and a lift sending the loops to `1` is excluded.
Catalogue: rt-con-construction-functor-av. -/
theorem not_isLocalization_pt_bg (W : MorphismProperty (Discrete PUnit.{1})) :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star G₂)).IsLocalization W := by
  intro hW
  let killLoops : SingleObj G₂ ⥤ SingleObj G₂ :=
    { obj := fun _ => SingleObj.star G₂
      map := fun _ => (1 : G₂)
      map_id := fun _ => rfl
      map_comp := fun _ _ => (mul_one (1 : G₂)).symm }
  let e : (Functor.const (Discrete PUnit.{1})).obj (SingleObj.star G₂) ⋙ 𝟭 _ ≅
      (Functor.const (Discrete PUnit.{1})).obj (SingleObj.star G₂) ⋙ killLoops :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  let η := (Localization.fullyFaithfulWhiskeringLeft _ W (SingleObj G₂)).preimageIso e
  let σ : G₂ := Multiplicative.ofAdd 1
  have hn := η.hom.naturality (X := SingleObj.star G₂) (Y := SingleObj.star G₂) σ
  let g : G₂ := η.hom.app (SingleObj.star G₂)
  change g * σ = 1 * g at hn
  rw [one_mul, mul_eq_left] at hn
  exact absurd hn (by decide)

/-- The trivial `ℤ/2`-set `PUnit`, as a weak invariant. -/
def trivialInvariant : WeakInvariants (Discrete G₂) Pt (Type) where
  functor := (Functor.const Pt).obj PUnit.{1}
  linear :=
    { μₗ := fun _ _ => 𝟙 _
      δₗ := fun _ _ => 𝟙 _
      μₗ_comp_δₗ := fun _ _ => Category.comp_id _
      δₗ_comp_μₗ := fun _ _ => Category.comp_id _ }

/-- Test (the `ℤ/2` model): the `ℤ/2`-fixed points of `Av_*(X)` are `X`, for every averaging of
the trivial action of `ℤ/2` on `Type`.
Catalogue: rt-con-l-s-averaging-functor. -/
theorem averaging_fixedPoints
    (A : Averaging (Discrete G₂) Pt (Type) (⟨⟨⟩⟩ : Pt)) (X : Type) :
    Nonempty ((trivialInvariant ⟶ A.av.obj X) ≃ X) :=
  ⟨(A.adj.homEquiv trivialInvariant X).symm.trans
    { toFun := fun f => f PUnit.unit
      invFun := fun x => TypeCat.ofHom fun _ => x
      left_inv := fun f => by ext ⟨⟩; rfl
      right_inv := fun _ => rfl }⟩

/-- A `ℤ/2`-set `X` as a weak invariant, the constant functor at `X`, `μ_g = (g • -)`. -/
def gSetOfMulAction (X : Type) [MulAction G₂ X] : WeakInvariants (Discrete G₂) Pt (Type) where
  functor := (Functor.const _).obj X
  linear :=
    { μₗ g _ := (TypeCat.ofHom fun x : X => g.as • x : X ⟶ X)
      δₗ g _ := (TypeCat.ofHom fun x : X => g.as⁻¹ • x : X ⟶ X)
      μₗ_naturality_left {c c'} f _ := by
        obtain ⟨c⟩ := c; obtain ⟨c'⟩ := c'; obtain rfl : c = c' := Discrete.eq_of_hom f; rfl
      μₗ_naturality_right _ _ _ _ := rfl
      μₗ_associativity g h _ := by ext x; exact mul_smul g.as h.as (show X from x)
      μₗ_unitality _ := by ext x; exact (one_smul G₂ (show X from x)).symm
      δₗ_naturality_left {c c'} f _ := by
        obtain ⟨c⟩ := c; obtain ⟨c'⟩ := c'; obtain rfl : c = c' := Discrete.eq_of_hom f; rfl
      δₗ_naturality_right _ _ _ _ := rfl
      δₗ_associativity g h _ := by
        ext x
        change (g.as * h.as)⁻¹ • (show X from x) = h.as⁻¹ • g.as⁻¹ • (show X from x)
        rw [mul_inv_rev, mul_smul]
      δₗ_unitality_inv _ := by
        ext x
        change (show X from x) = (1 : G₂)⁻¹ • (show X from x)
        rw [inv_one, one_smul]
      μₗ_comp_δₗ g _ := by ext x; exact inv_smul_smul g.as (show X from x)
      δₗ_comp_μₗ g _ := by ext x; exact smul_inv_smul g.as (show X from x) }

/-- `Bool` with the trivial action of `ℤ/2`. -/
def TrivTwo : Type := Bool

instance : MulAction G₂ TrivTwo where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Non-instance: `C^{ℤ/2}` remembers the action: the regular `ℤ/2`-set and the trivial
two-element one have isomorphic images under `oblv`, but are not isomorphic in `C^{ℤ/2}`.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakInvariants_regular_not_iso_trivial :
    Nonempty ((WeakInvariants.oblv (⟨⟨⟩⟩ : Pt)).obj (gSetOfMulAction G₂) ≅
      (WeakInvariants.oblv (⟨⟨⟩⟩ : Pt)).obj (gSetOfMulAction TrivTwo)) ∧
    ¬ Nonempty (gSetOfMulAction G₂ ≅ gSetOfMulAction TrivTwo) := by
  refine ⟨⟨Equiv.toIso (Fintype.equivOfCardEq (α := G₂) (β := Bool) rfl)⟩, ?_⟩
  rintro ⟨e⟩
  let σ : G₂ := Multiplicative.ofAdd 1
  let φ := e.hom.τ.app (⟨⟨⟩⟩ : Pt)
  have hc := ConcreteCategory.congr_hom (e.hom.comm (⟨σ⟩ : Discrete G₂) ⟨⟨⟩⟩)
    ((1 : G₂) : (gSetOfMulAction G₂).functor.obj ⟨⟨⟩⟩)
  change φ ((1 : G₂) : (gSetOfMulAction G₂).functor.obj ⟨⟨⟩⟩) =
    φ ((σ * 1 : G₂) : (gSetOfMulAction G₂).functor.obj ⟨⟨⟩⟩) at hc
  have hi := congrArg (fun f => (f : gSetOfMulAction G₂ ⟶ _).τ.app (⟨⟨⟩⟩ : Pt)) e.hom_inv_id
  have hinj : Function.Injective φ := fun a b hab => by
    have ha := ConcreteCategory.congr_hom hi a
    have hb := ConcreteCategory.congr_hom hi b
    exact ha.symm.trans ((congrArg (e.inv.τ.app (⟨⟨⟩⟩ : Pt)) hab).trans hb)
  have h : (1 : G₂) = Multiplicative.ofAdd 1 * 1 := hinj hc
  exact absurd h (by decide)

end Z2

section TrivialGroup

/-- The trivial group (`Discrete PUnit`) acts trivially on the point. -/
@[reducible] def unitPtLeft : MonoidalLeftAction (Discrete PUnit.{1}) Pt where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- The trivial group (`Discrete PUnit`) acts trivially on `Type`. -/
@[reducible] def unitTypeLeft : MonoidalLeftAction (Discrete PUnit.{1}) (Type) where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

attribute [local instance] unitPtLeft unitTypeLeft

/-- For the trivial group, every equivariance `μₗ` is the identity (unitality). -/
theorem unit_μₗ_eq_id (F : WeakInvariants (Discrete PUnit.{1}) Pt (Type))
    (a : Discrete PUnit.{1}) (t : Pt) : μₗ F.functor a t = 𝟙 _ := by
  obtain ⟨⟨⟩⟩ := a
  have h := μₗ_unitality F.functor (C := Discrete PUnit.{1}) t
  rw [show F.functor.map (λₗ[Discrete PUnit.{1}] t).hom = 𝟙 _ from F.functor.map_id _,
    Category.comp_id] at h
  exact h.symm

/-- A morphism of `Type` as a morphism of weak invariants of the trivial group. -/
def unitHomOfMap (F G : WeakInvariants (Discrete PUnit.{1}) Pt (Type))
    (f : F.functor.obj ⟨⟨⟩⟩ ⟶ G.functor.obj ⟨⟨⟩⟩) : F ⟶ G where
  τ :=
    { app t := by obtain ⟨⟨⟩⟩ := t; exact f
      naturality t t' u := by
        obtain ⟨⟨⟩⟩ := t; obtain ⟨⟨⟩⟩ := t'
        obtain rfl : u = 𝟙 _ := Subsingleton.elim _ _
        rw [F.functor.map_id, G.functor.map_id, Category.id_comp, Category.comp_id] }
  comm a t := by
    obtain ⟨⟨⟩⟩ := t
    rw [unit_μₗ_eq_id, unit_μₗ_eq_id, Category.comp_id]
    exact (Category.id_comp _).symm

/-- Degenerate: for the trivial group acting trivially, `oblv : C^H → C` is an equivalence
(`C^1 ≃ C`).
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
theorem weakInvariants_trivialGroup_oblv_isEquivalence :
    (WeakInvariants.oblv (𝒜 := Discrete PUnit.{1}) (C := Type) (⟨⟨⟩⟩ : Pt)).IsEquivalence where
  faithful.map_injective {F G} f g h := by
    apply WeakInvariants.Hom.ext
    ext ⟨⟨⟩⟩ : 2
    exact h
  full.map_surjective {F G} f := ⟨unitHomOfMap F G f, rfl⟩
  essSurj.mem_essImage X :=
    ⟨{ functor := (Functor.const Pt).obj X
       linear :=
         { μₗ := fun _ _ => 𝟙 _
           δₗ := fun _ _ => 𝟙 _
           μₗ_comp_δₗ := fun _ _ => Category.comp_id _
           δₗ_comp_μₗ := fun _ _ => Category.comp_id _ } }, ⟨Iso.refl _⟩⟩

end TrivialGroup

end CategoryTheory.AveragingSanity
